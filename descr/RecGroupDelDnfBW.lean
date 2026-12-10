module

public import Erlang.program
public import RecGroupUpdLawsBW
public import RecGroupDelFlag

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update/5` deleting a key at any static key type of a static map type of a recursive group (the port of the
delete chain of `MapUpdateKr`, `upd_dnf_nil_del`, `upd_dnf_neg_del` and `del_update`, to leveled classes): the named
keys give map fields of a level, at most two per key (`dg_named_delBW`), the box and the widened kinds those of
`RecGroupUpdBoxBW`/`RecGroupUpdWidBW`, and the maps are those `UpdSemD` gives. -/

section
variable {E Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}

/-- `map_put_key_leaf/4` keeps the literals of a class holding the value, putting a value or deleting. -/
theorem put_leafMBW (ob : OptBase Ty V den K) (inc : ∀ {a}, E a → Ty a) (a : String) {v : Term} (hv : E v) {ov : Term}
    (hov : ov = .atom "false" ∨ (ov = .atom "true" ∧ v = .map [])) {lit : Term} (hl : MLit E lit) :
    ∃ lit', Elixir.Module.Types.Descr.«map_put_key_leaf/4» lit (.atom a) v ov = .ok lit' ∧
      MLit E lit' ∧ IsLeaf lit' := by
  have hl₀ := hl
  obtain ⟨⟨k, tag, l, rfl, g, sl⟩, -, -⟩ := hl
  have fv : FieldValue E (.tuple #[v, ov]) := by
    rcases hov with rfl | ⟨rfl, -⟩
    · exact ⟨v, Bool.false, rfl, hv⟩
    · exact ⟨v, Bool.true, rfl, hv⟩
  obtain ⟨k', l', runS, leaf, ml', -⟩ := store_leafL (den := den) ob inc g sl a fv
  rcases hov with rfl | ⟨rfl, rfl⟩
  · refine ⟨_, ?_, ml', ⟨k', tag, fieldsTerm l', rfl⟩⟩
    unfold Elixir.Module.Types.Descr.«map_put_key_leaf/4»
    simp [runS, leaf]
  · by_cases hc : tag = .atom "closed"
    · subst hc
      refine ⟨_, ?_, hl₀, ⟨k, .atom "closed", fieldsTerm l, rfl⟩⟩
      unfold Elixir.Module.Types.Descr.«map_put_key_leaf/4»
      simp [eqq_val, Lynx.Term.compare_self, Lynx.Except.guard, boolAtom]
    · refine ⟨_, ?_, ml', ⟨k', tag, fieldsTerm l', rfl⟩⟩
      unfold Elixir.Module.Types.Descr.«map_put_key_leaf/4»
      split <;> simp_all

theorem put_topMBW (ob : OptBase Ty V den K) (inc : ∀ {a}, E a → Ty a) (a : String) {v : Term} (hv : E v) {ov : Term}
    (hov : ov = .atom "false" ∨ (ov = .atom "true" ∧ v = .map [])) (k : Int) :
    ∃ lit', Elixir.Module.Types.Descr.«map_put_key_leaf/4» (.tuple #[.integer k, .atom "open", .nil]) (.atom a)
        v ov = .ok lit' ∧ MLit E lit' ∧ IsLeaf lit' := by
  have sl : FieldsV E [] := ⟨by simp, by simp⟩
  have fv : FieldValue E (.tuple #[v, ov]) := by
    rcases hov with rfl | ⟨rfl, -⟩
    · exact ⟨v, Bool.false, rfl, hv⟩
    · exact ⟨v, Bool.true, rfl, hv⟩
  obtain ⟨k', l', runS, leaf, ml', -⟩ := store_leafL (den := den) ob inc (Or.inl rfl) sl a fv
  refine ⟨_, ?_, ml', ⟨k', .atom "open", fieldsTerm l', rfl⟩⟩
  unfold Elixir.Module.Types.Descr.«map_put_key_leaf/4»
  have e : fieldsTerm ([] : List (Term × Term)) = .nil := rfl
  rw [e] at runS
  rcases hov with rfl | ⟨rfl, rfl⟩ <;> simp [runS, leaf]

/-- `map_put_key_bdd/5` keeps the literals of a class holding the value, putting a value or deleting. -/
theorem put_bdd_memBW (ob : OptBase Ty V den K) (inc : ∀ {a}, E a → Ty a) (a : String) {v : Term} (hv : E v) {ov : Term}
    (hov : ov = .atom "false" ∨ (ov = .atom "true" ∧ v = .map [])) :
    ∀ (ok : Term → Prop) (r : Term), Bdd ok r → (∀ t, ok t → MLit E t ∧ Lacks a t) → ∀ p : Bool,
      ∃ r', Elixir.Module.Types.Descr.«map_put_key_bdd/5» r (.atom a) v ov (boolAtom p) = .ok r' ∧
        Bdd (MLit E) r' := by
  refine Bdd.induction (P := fun ok r => (∀ t, ok t → MLit E t ∧ Lacks a t) → ∀ p : Bool, ∃ r',
      Elixir.Module.Types.Descr.«map_put_key_bdd/5» r (.atom a) v ov (boolAtom p) = .ok r' ∧
        Bdd (MLit E) r') ?_ ?_ ?_ ?_
  · intro ok _ p
    cases p
    · obtain ⟨lit', run, ml', il'⟩ := put_topMBW (den := den) ob inc a hv hov 61102469
      refine ⟨lit', ?_, by obtain ⟨k, x, y, rfl⟩ := il'; exact Bdd.leaf_iff.mpr ml'⟩
      simp only [boolAtom] at run ⊢
      simp [Elixir.Module.Types.Descr.«map_put_key_bdd/5», run]
    · refine ⟨.atom "bdd_top", ?_, Bdd.top⟩
      simp [Elixir.Module.Types.Descr.«map_put_key_bdd/5», boolAtom]
  · intro ok _ p
    refine ⟨.atom "bdd_bot", ?_, Bdd.bot⟩
    simp [Elixir.Module.Types.Descr.«map_put_key_bdd/5»]
  · intro ok k x y okl hok p
    obtain ⟨ml, -⟩ := hok _ okl
    obtain ⟨lit', run, ml', il'⟩ := put_leafMBW (den := den) ob inc a hv hov ml
    refine ⟨lit', ?_, by obtain ⟨k, x, y, rfl⟩ := il'; exact Bdd.leaf_iff.mpr ml'⟩
    simp [Elixir.Module.Types.Descr.«map_put_key_bdd/5», run]
  · intro ok h lit c u d il okl _ _ _ ic iu id hok p
    obtain ⟨ml, -⟩ := hok _ okl
    have hok' : ∀ t, Above ok lit t → MLit E t ∧ Lacks a t := fun t ht => hok t ht.1
    obtain ⟨lit', rl, ml', il'⟩ := put_leafMBW (den := den) ob inc a hv hov ml
    obtain ⟨c', rc, wc⟩ := ic hok' Bool.true
    obtain ⟨u', ru, wu⟩ := iu hok' p
    obtain ⟨d', rd, wd⟩ := id hok' p
    have bc := put_before wc lit'
    have bu := put_before wu lit'
    have bd := put_before wd lit'
    obtain ⟨r, rr, wr, -⟩ := put_node (V := Unit) (den := fun _ _ => True) ml' il' wc wu wd _ rfl
    refine ⟨r, ?_, wr⟩
    have rc' : Elixir.Module.Types.Descr.«map_put_key_bdd/5» c (.atom a) v ov (.atom "true") = .ok c' := rc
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
theorem put_linesLmBW {n : Nat} (hn : K + 4 ≤ n) (a : String) {v : Term} (hv : B v) {ov : Term}
    (hov : ov = .atom "false" ∨ (ov = .atom "true" ∧ v = .map [])) {P : MW V → Prop}
    (lp : LeafPut Ty den a v ov P) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hc : fcost lines ≤ M) :
    ∃ bdds : List Term, (∀ (ow : Bool) (Fo : Term),
        (ow = Bool.true → Elixir.Module.Types.Descr.«map_dnf_fetch_static/2» (D (n + 3)) (Term.list lines) (.atom a) =
          .ok Fo) →
        Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 3)) (Term.list lines) (.atom a)
          (.tuple #[.tuple #[.atom "constant", .tuple #[v, ov]], .atom "force"]) (.atom "true")
          (boolAtom ow) = .ok (.tuple #[Term.list bdds, if ow then Fo else .atom "nil"])) ∧ bdds.length ≤ 1 ∧
      (∀ b ∈ bdds, MField (F (fcost lines)) b) ∧
      ∀ w, (∃ b ∈ bdds, denMF Ty den b w = Bool.true) ↔
        P w ∧ ∃ L ∈ lines, ∃ o, InMLine den L (setK a o w) := by
  have hvF : F (fcost lines) v := lvl_le mono (Nat.zero_le _) (inB hv)
  have incF : ∀ {x}, F (fcost lines) x → Ty x := fun h => sub h
  obtain ⟨r, rr, fr, kr, sr⟩ := mdnf_popL ob mz obT mono inB subB sub ops cv hn a lines hl hc
  rcases kr with ⟨k, rfl⟩ | wr
  · obtain ⟨lit', run, ml', il', sem⟩ := lp.top k
    obtain ⟨lit'', run', ml'', -⟩ := put_topMBW (den := den) obT incF a hvF hov k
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
  obtain ⟨r'', run', wr''⟩ := put_bdd_memBW (den := den) obT incF a hvF hov _ r (bdd_and wF wr)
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
    rw [denMF_bdd (wr'.mono fun _ h => h), ← sr, denMF_bdd wr₀]
    by_cases hp : P w
    · rw [(sem w).1 hp]; simp [hp]
    · rw [(sem w).2 rfl hp]; simp [hp]

end

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4)) (obT : OptBase Ty V den K)
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inB : ∀ {a}, B a → F 0 a) (subB : ∀ {a}, B a → Ty a)
  (sub : ∀ {i a}, F i a → Ty a) (ops : ∀ S i, i < M → OptUAt (F i) (F i) (F (i + 1)) V den K S)
  (cv : ∀ {x}, MField B x → ∀ w, denMF B den x w = denMF Ty den x w)
  (resp : ∀ {i j e e' v}, F i e → F j e' → compare (fuel e e') e e' = .eq → den e' v → den e v)
include ob mz obT mono inB subB sub ops cv resp

/-- The end of the general clause of `map_update_named_key/5` deleting a key: the single group of rests gets the
absent field. -/
theorem dg_del_tailBW {m : Nat} (hm : K + 2 ≤ m) (a : String) (keep : Bool)
    (pairs : List Term) (hp : UpdQ B a absF Bool.true pairs) {J : Nat} (hJ : pairs.length ≤ J) (hJM : J ≤ M) :
    ∃ bdds, (∀ κ : Term → Except Exception Term, (do
        let p ← Elixir.Module.Types.Descr.«map_update_maybe_apply_callback/2» (D (m + 1)) (Term.list pairs)
          (delOpK keep)
        let groups ← Erlang.lists.«foldl/3» (D (m + 1))
          (.function false "Elixir.Module.Types.Descr" "-map_update_named_key/5-fun-1-" 2 #[]) (.map []) p
        let l ← Erlang.maps.«to_list/1» groups
        let b ← Erlang.lists.«map/2» (D (m + 1)) (.function false "Elixir.Module.Types.Descr" "-map_update_named_key/5-fun-2-" 1
          #[.atom a]) l
        κ b) = κ (Term.list bdds)) ∧ bdds.length ≤ 2 ∧
      (∀ b ∈ bdds, MField (F J) b ∧ MField Ty b) ∧
      ∀ w, (∃ b ∈ bdds, denMF Ty den b w = Bool.true) ↔
        w (.atom a) = none ∧ WithF B den absF pairs (eraseK a w) := by
  have hp' : UpdQ B a (.tuple #[.map [], .atom "false"]) Bool.true pairs := fun q mq => by
    obtain ⟨f, b, rfl, hf, fb, ob'⟩ := hp q mq
    exact ⟨f, b, rfl, Or.inr ⟨rfl, hf.elim id (·.2)⟩, fb, ob'⟩
  have hk : ∀ q ∈ pairs, ∃ f b, q = .tuple #[f, b] ∧ UKey (.map []) f := fun q mq => by
    obtain ⟨f, b, rfl, hf, -⟩ := hp' q mq
    exact ⟨f, b, rfl, hf.elim Or.inl fun h => Or.inr h.2⟩
  obtain ⟨entries, rg, inv, len⟩ := updk_group_fold (m + 1) pairs hk
  obtain ⟨bdds, rb, lb, fb, sb⟩ := updk_group_bdds ob mz obT mono inB subB sub ops cv resp hm a ob.none pairs hp'
    entries inv len hJ hJM
  refine ⟨bdds, fun κ => ?_, by rw [lb]; exact updk_ukeys_le_two fun e me => (inv.1 e me).1, fb, fun w => (sb w).trans ⟨fun h => h.elim (fun h' => absurd h'.1
    (fun ⟨x, _, hx⟩ => ob.den_none x hx)) id, Or.inr⟩⟩
  simp [Elixir.Module.Types.Descr.«map_update_maybe_apply_callback/2», rg, Erlang.maps.«to_list/1», rb]

/-- The general clause of `map_update_named_key/5` deleting a key, for `:keep` and `:reject`: the maps of the lines
whose key holds a value, without the key, and with `:keep`, those without the key; map fields of the level twice the
cost of the lines, and the old field `fcost` levels up. -/
theorem dg_del_linesBW {n : Nat} (hn : K + 4 ≤ n) (a : String) (keep : Bool)
    (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (ow : Term) (hc : 2 * fcost lines ≤ M) :
    ∃ (bdds : List Term) (Fo : Term), Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 3)) (Term.list lines)
        (.atom a) (delOpK keep) (.atom "true") ow = .ok (.tuple #[Term.list bdds, Fo]) ∧ bdds.length ≤ 2 ∧
      (∀ b ∈ bdds, MField (F (2 * fcost lines)) b ∧ MField Ty b) ∧
      FieldValue (F (fcost lines)) Fo ∧ (∀ o, FieldSem den Fo o ↔ ∃ L ∈ lines, LongM den L a o) ∧
      ∀ w, (∃ b ∈ bdds, denMF Ty den b w = Bool.true) ↔
        w (.atom a) = none ∧ ((∃ L ∈ lines, ∃ x, InMLine den L (setK a (some x) w)) ∨
          (keep = Bool.true ∧ ∃ L ∈ lines, InMLine den L w)) := by
  have fvB : ∀ {f} (j : Nat), FieldValue B f → FieldValue (F j) f := fun j h =>
    let ⟨t, o, e, ht⟩ := h; ⟨t, o, e, lvl_le mono (Nat.zero_le _) (inB ht)⟩
  unfold Elixir.Module.Types.Descr.«map_update_named_key/5»
  split
  · rename_i h; simp at h
  · rename_i h _; cases keep <;> simp [modeT, absF] at h
  rotate_left
  · rename_i h₁ h₂ _; exact absurd rfl h₂
  -- Both paths give the pairs of the lines and their old field.
  have tail : ∀ (pairs : List Term), UpdQ B a absF Bool.true pairs → pairs.length ≤ 2 * fcost lines →
      (∀ w, WithF B den absF pairs (eraseK a w) ↔ (∃ L ∈ lines, ∃ x, InMLine den L (setK a (some x) w)) ∨
        (keep = Bool.true ∧ ∃ L ∈ lines, InMLine den L (setK a none w))) →
      ∃ bdds, (∀ κ : Term → Except Exception Term, (do
        let p ← Elixir.Module.Types.Descr.«map_update_maybe_apply_callback/2» (D (n + 3)) (Term.list pairs)
          (delOpK keep)
        let groups ← Erlang.lists.«foldl/3» (D (n + 3))
          (.function false "Elixir.Module.Types.Descr" "-map_update_named_key/5-fun-1-" 2 #[]) (.map []) p
        let l ← Erlang.maps.«to_list/1» groups
        let b ← Erlang.lists.«map/2» (D (n + 3)) (.function false "Elixir.Module.Types.Descr" "-map_update_named_key/5-fun-2-" 1
          #[.atom a]) l
        κ b) = κ (Term.list bdds)) ∧ bdds.length ≤ 2 ∧ (∀ b ∈ bdds, MField (F (2 * fcost lines)) b ∧ MField Ty b) ∧
      ∀ w, (∃ b ∈ bdds, denMF Ty den b w = Bool.true) ↔
        w (.atom a) = none ∧ ((∃ L ∈ lines, ∃ x, InMLine den L (setK a (some x) w)) ∨
          (keep = Bool.true ∧ ∃ L ∈ lines, InMLine den L w)) := by
    intro pairs hp lp sA
    obtain ⟨bdds, rb, lb, fb, sb⟩ := dg_del_tailBW ob mz obT mono inB subB sub ops cv resp (m := n + 2) (by omega) a
      keep pairs hp lp hc
    refine ⟨bdds, rb, lb, fb, fun w => (sb w).trans ?_⟩
    rw [sA]
    refine ⟨fun ⟨hn, h⟩ => ⟨hn, ?_⟩, fun ⟨hn, h⟩ => ⟨hn, ?_⟩⟩
    all_goals
      have e : setK a none w = w := by funext κ; by_cases h' : κ = .atom a <;> simp [setK, h', hn]
      first | (rw [e] at h; exact h) | (rw [e]; exact h)
  split
  · rename_i _ _ f heq
    -- One open line without negations: the shortcut.
    obtain ⟨L, rest, rfl⟩ : ∃ L rest, lines = L :: rest := by
      cases lines with
      | nil => simp [Term.list] at heq
      | cons L rest => exact ⟨L, rest, rfl⟩
    simp only [Term.list, Term.cons.injEq] at heq
    obtain ⟨rfl, hr⟩ := heq
    obtain rfl : rest = [] := by cases rest <;> simp_all [Term.list]
    obtain ⟨⟨tag, l, negs, eL, g, sl, lits⟩, ne⟩ := hl _ List.mem_cons_self
    obtain ⟨rfl, rfl, en⟩ := tuple3_inj eL
    obtain rfl : negs = [] := by
      cases negs with
      | nil => rfl
      | cons x xs => simp [Term.list] at en
    have ne : ∃ w, InMLine den (.tuple #[.atom "open", fieldsTerm l, Term.list []]) w := ne
    obtain ⟨k, rpop, -, rest', -⟩ := pop_pairO (den := den) ob g sl a
    obtain ⟨k', P, acc', Q, rs, rp, -, -, uQ, sA, lQ⟩ := dg_line_pairs_del ob mz obT mono inB subB sub ops cv resp
      (n := n + 1) (by omega) a keep g sl (by simp) ne (j := 0) (fvB 0 (none_fieldO (den := den) ob).1)
      (by rw [lineCost_eq]; simp [fcost, lineCost, tlen] at hc ⊢; omega)
    have hP : k' = k ∧ P = [] := by
      simp only [Elixir.Module.Types.Descr.«map_split_key_line/5», rpop, Lynx.Except.ok_bind] at rs
      cases hfo : Elixir.Module.Types.Descr.«field_opt_union/3» (D (n + 1 + 2)) (fieldAt (.atom "open") l a)
          (.tuple #[.map [], .atom "false"]) (.map []) with
      | error err => rw [hfo] at rs; cases rs
      | ok c =>
        rw [hfo] at rs
        simp only [Lynx.Except.ok_bind, pure, Except.pure, Except.ok.injEq, Term.tuple.injEq, Array.mk.injEq,
          List.cons.injEq, and_true] at rs
        obtain ⟨-, -, e₁, e₂⟩ := rs
        refine ⟨by simpa using e₁.symm, ?_⟩
        cases P with
        | nil => rfl
        | cons x xs => simp [Term.list] at e₂
    obtain ⟨rfl, rfl⟩ := hP
    obtain ⟨w₀, hw₀⟩ := ne
    have h₀ := (inMLine_iff (negs := []) .. |>.mp hw₀).1
    obtain ⟨bdds, rb, lb, fb, sb⟩ := tail Q uQ (by rw [lineCost_eq] at lQ; simp [fcost, lineCost, tlen] at lQ ⊢; omega)
      (fun w => by simpa using sA w)
    refine ⟨bdds, _, ?_, lb, fb, fvB _ (fieldAt_okO ob g sl a), fun o => ?_, sb⟩
    · simp only [rpop, rp, Lynx.Except.ok_bind]
      exact rb fun b => pure (.tuple #[b, fieldAt (.atom "open") l a])
    · rw [lit_valuesO ob g a h₀ o]
      simp only [List.mem_singleton, exists_eq_left, LongM]
      exact ⟨fun ⟨w, hw, wa⟩ => ⟨w, (inMLine_iff (negs := [])).mpr ⟨hw, by simp⟩, wa⟩,
        fun ⟨w, hw, wa⟩ => ⟨w, ((inMLine_iff (negs := [])).mp hw).1, wa⟩⟩
  · -- Otherwise, the fold over the lines.
    obtain ⟨pr, Fo, runF, hF, sF, uQ, sA, lpr⟩ := dg_del_fold_lines ob mz obT mono inB subB sub ops cv resp hn a keep
      lines hl (by omega)
    have revW : ∀ f u, WithF B den f pr.reverse u ↔ WithF B den f pr u := fun f u => by
      simp [WithF]
    obtain ⟨bdds, rb, lb, fb, sb⟩ := tail pr.reverse (fun q mq => uQ q (List.mem_reverse.mp mq)) (by simpa using lpr)
      (fun w => (revW _ _).trans (sA w))
    refine ⟨bdds, Fo, ?_, lb, fb, hF, sF, sb⟩
    simp only [pure_bind, runF, reverse1_list, Lynx.Except.ok_bind]
    exact rb fun b => pure (.tuple #[b, Fo])

/-- `map_update_named_key/5` deleting a key, asking for the old field: the maps `DelAt` gives, when building, over the
semantic class. -/
theorem dg_del_key_semBW {n : Nat} (hn : K + 4 ≤ n) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hc : 2 * fcost lines ≤ M) {md : String} (hmd : Mode md)
    (a : String) (bd : Bool) :
    ∃ (ba : List Term) (Fo : Term), Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 3)) (Term.list lines)
        (.atom a) (cOp (.map []) Bool.true md) (boolAtom bd) (.atom "true") = .ok (.tuple #[Term.list ba, Fo]) ∧
      FieldValue (F (fcost lines)) Fo ∧ (bd = Bool.false → ba = []) ∧
      (bd = Bool.true → (∀ b ∈ ba, MField (F (2 * fcost lines)) b ∧ MField Ty b) ∧ ba.length ≤ 2 ∧
        ∀ w, (∃ b ∈ ba, denMF Ty den b w = Bool.true) ↔ DelAt (fun u => ∃ L ∈ lines, InMLine den L u) md a w) := by
  obtain ⟨Fo, rF, hF, -⟩ := mdnf_fetchL ob mz mono inB (fun i hi => ops [] i hi) resp hn a lines hl (by omega)
  cases bd
  · exact ⟨[], Fo, by simp [Elixir.Module.Types.Descr.«map_update_named_key/5», boolAtom, Lynx.Term.isMember,
      Term.list, rF], hF, fun _ => rfl, fun h => (by cases h)⟩
  rcases hmd with rfl | rfl | rfl
  · obtain ⟨ba, rba, lba, fba, sba⟩ := put_linesLmBW ob mz obT mono inB subB sub ops cv hn a ob.none
      (Or.inr ⟨rfl, rfl⟩) (leafPut_delO obT a) lines hl (by omega)
    refine ⟨ba, Fo, by simpa [boolAtom, cOp] using rba Bool.true Fo fun _ => rF, hF, fun h => (by cases h), fun _ =>
      ⟨fun b mb => ⟨mfield_lvl mono (by omega) (fba b mb), OField.mono (fun _ h => MLit.mono (fun _ h => sub h) h)
        (fba b mb)⟩, by omega, fun w => (sba w).trans ⟨fun ⟨hn, L, mL, o, hL⟩ => ⟨hn, ?_⟩, fun ⟨hn, h⟩ => ⟨hn, ?_⟩⟩⟩⟩
    · cases o with
      | none => rw [setK_none_self hn] at hL; exact Or.inr ⟨by simp, L, mL, hL⟩
      | some x => exact Or.inl ⟨x, L, mL, hL⟩
    · rcases h with ⟨x, L, mL, hL⟩ | ⟨-, L, mL, hL⟩
      · exact ⟨L, mL, some x, hL⟩
      · exact ⟨L, mL, none, by rw [setK_none_self hn]; exact hL⟩
  · rw [show cOp (.map []) Bool.true "keep" = delOpK Bool.true from rfl]
    obtain ⟨ba, F', rb, lba, fba, hF', -, sba⟩ := dg_del_linesBW ob mz obT mono inB subB sub ops cv resp hn a Bool.true
      lines hl (.atom "true") hc
    refine ⟨ba, F', by simpa [boolAtom] using rb, hF', fun h => (by cases h), fun _ =>
      ⟨fba, lba, fun w => (sba w).trans ?_⟩⟩
    unfold DelAt
    constructor
    · rintro ⟨hn, ⟨L, mL, x, h⟩ | ⟨hk, L, mL, h⟩⟩
      · exact ⟨hn, Or.inl ⟨x, L, mL, h⟩⟩
      · exact ⟨hn, Or.inr ⟨(by first | (cases hk; done) | simp), L, mL, h⟩⟩
    · rintro ⟨hn, ⟨x, L, mL, h⟩ | ⟨hk, L, mL, h⟩⟩
      · exact ⟨hn, Or.inl ⟨L, mL, x, h⟩⟩
      · exact ⟨hn, Or.inr ⟨(by first | rfl | exact absurd rfl hk), L, mL, h⟩⟩
  · rw [show cOp (.map []) Bool.true "reject" = delOpK Bool.false from rfl]
    obtain ⟨ba, F', rb, lba, fba, hF', -, sba⟩ := dg_del_linesBW ob mz obT mono inB subB sub ops cv resp hn a Bool.false
      lines hl (.atom "true") hc
    refine ⟨ba, F', by simpa [boolAtom] using rb, hF', fun h => (by cases h), fun _ =>
      ⟨fba, lba, fun w => (sba w).trans ?_⟩⟩
    unfold DelAt
    constructor
    · rintro ⟨hn, ⟨L, mL, x, h⟩ | ⟨hk, L, mL, h⟩⟩
      · exact ⟨hn, Or.inl ⟨x, L, mL, h⟩⟩
      · exact ⟨hn, Or.inr ⟨(by first | (cases hk; done) | simp), L, mL, h⟩⟩
    · rintro ⟨hn, ⟨x, L, mL, h⟩ | ⟨hk, L, mL, h⟩⟩
      · exact ⟨hn, Or.inl ⟨L, mL, x, h⟩⟩
      · exact ⟨hn, Or.inr ⟨(by first | rfl | exact absurd rfl hk), L, mL, h⟩⟩



/-- `map_update_named_keys/8` deleting the keys, asking for the old values, on a static type: the maps `DelAt` gives at
the keys, when building, and the old values one level per key above the fields fetched. -/
theorem dg_named_delBW {n : Nat} (hn : K + 4 ≤ n) {md : String} (hmd : Mode md)
    (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hc : 2 * fcost lines ≤ M)
    (req bd : Bool) (st : Bool) (jB : Nat) (hjB : 2 * fcost lines ≤ jB) :
    ∀ (ks : List String) (Bs : List Term) (f : Bool) (T Er : Term) (j : Nat), F j T → fcost lines ≤ j →
      j + ks.length ≤ M →
      ∃ (B' : List Term) (f' : Bool) (T' Er' : Term),
        Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 4)) (.tuple #[T, Term.list Bs, Er, boolAtom f])
          (Term.list lines) (Term.list (ks.map Term.atom)) (cOp (.map []) Bool.true md) (boolAtom req) (boolAtom st)
          (.atom "true") (boolAtom bd) = .ok (.tuple #[T', Term.list B', Er', boolAtom f']) ∧ F (j + ks.length) T' ∧
        (bd = Bool.false → B' = Bs) ∧
        (bd = Bool.true → (∀ b ∈ Bs, MField (F jB) b) → (∀ b ∈ B', MField (F jB) b) ∧
          B'.length ≤ Bs.length + 2 * ks.length ∧
          ∀ w, (∃ b ∈ B', denMF Ty den b w = Bool.true) ↔ (∃ b ∈ Bs, denMF Ty den b w = Bool.true) ∨
            ∃ a ∈ ks, DelAt (fun u => ∃ L ∈ lines, InMLine den L u) md a w) := by
  have loop : ∀ (ks : List String) (Bs : List Term) (f : Bool) (T Er : Term) (j : Nat), F j T → fcost lines ≤ j →
      j + ks.length ≤ M →
      ∃ (B' : List Term) (f' : Bool) (T' Er' : Term),
        Erlang.lists.«foldl_1/3» (D (n + 4))
          (.function false "Elixir.Module.Types.Descr" "-map_update_named_keys/8-fun-0-" 2
            #[Term.list lines, cOp (.map []) Bool.true md, boolAtom req, boolAtom st, boolAtom bd, .atom "true",
              boolAtom (decide (md = "force"))])
          (.tuple #[T, Term.list Bs, Er, boolAtom f]) (Term.list (ks.map Term.atom)) =
          .ok (.tuple #[T', Term.list B', Er', boolAtom f']) ∧ F (j + ks.length) T' ∧
        (bd = Bool.false → B' = Bs) ∧
        (bd = Bool.true → (∀ b ∈ Bs, MField (F jB) b) → (∀ b ∈ B', MField (F jB) b) ∧
          B'.length ≤ Bs.length + 2 * ks.length ∧
          ∀ w, (∃ b ∈ B', denMF Ty den b w = Bool.true) ↔ (∃ b ∈ Bs, denMF Ty den b w = Bool.true) ∨
            ∃ a ∈ ks, DelAt (fun u => ∃ L ∈ lines, InMLine den L u) md a w) := by
    intro ks
    induction ks with
    | nil =>
      intro Bs f T Er j hT _ _
      exact ⟨Bs, f, T, Er, by simp [Erlang.lists.«foldl_1/3», Term.list], by simpa using hT, fun _ => rfl,
        fun _ fB => ⟨fB, by simp, fun w => by simp⟩⟩
    | cons a rest ih =>
      intro Bs f T Er j hT hcj hj
      simp only [List.length_cons] at hj
      obtain ⟨ba, Fo, rb, hF, bF, bT⟩ := dg_del_key_semBW ob mz obT mono inB subB sub ops cv resp (n := n) hn lines hl hc
        hmd a bd
      obtain ⟨t, o, rfl, ht⟩ := hF
      obtain ⟨e, re, se⟩ := obT.empty1 (m := n + 3) (by omega) (sub ht)
      obtain ⟨u, hu, ru, su⟩ := (ops [] j (by omega)).opt_unionU (lvl_le mono hcj ht) hT
      have ru := ru (n + 3) (by omega)
      have hT1 : F (j + 1) T := mono hT
      -- One step of the fold: the maps of the key are added, and the old values stay a type.
      obtain ⟨f₁, T₁, Er₁, step, hT₁⟩ : ∃ (f₁ : Bool) (T₁ Er₁ : Term),
          (D (n + 4)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_named_keys/8-fun-0-" 2
            #[Term.list lines, cOp (.map []) Bool.true md, boolAtom req, boolAtom st, boolAtom bd, .atom "true",
              boolAtom (decide (md = "force"))]) #[.atom a, .tuple #[T, Term.list Bs, Er, boolAtom f]] =
            .ok (.tuple #[T₁, Term.list (ba ++ Bs), Er₁, boolAtom f₁]) ∧ F (j + 1) T₁ := by
        have rb' : Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 3)) (Term.list lines) (.atom a)
            (cOp (.map []) Bool.true md) (boolAtom bd) (.atom "true") = .ok (.tuple #[Term.list ba, .tuple #[t, boolAtom o]]) := rb
        simp only [Erlang.program.«Elixir.Module.Types.Descr:-map_update_named_keys/8-fun-0-/2».pure,
          Elixir.Module.Types.Descr.«-map_update_named_keys/8-fun-0-/9»]
        rw [rb']
        rcases hmd with rfl | rfl | rfl <;> cases e <;> cases o <;> cases req <;> cases f <;> cases st <;>
          simp [re, Lynx.Term.isMember, Elixir.Module.Types.Descr.«opt_union/2», ru, boolAtom, Lynx.Except.andAlso,
            Lynx.Except.orElse, Erlang.erlang.«not/1», append_list] <;>
          first
          | exact ⟨_, _, _, ⟨rfl, rfl, rfl, rfl⟩, hu⟩
          | exact ⟨_, _, _, ⟨rfl, rfl, rfl, rfl⟩, hT1⟩
          | exact ⟨_, _, _, rfl, hu⟩
          | exact ⟨_, _, _, rfl, hT1⟩
          | exact hu
          | exact hT1
      obtain ⟨B', f', T', Er', r₁, hT', bF', bT'⟩ := ih (ba ++ Bs) f₁ T₁ Er₁ (j + 1) hT₁ (by omega) (by omega)
      refine ⟨B', f', T', Er', ?_, by simpa [Nat.add_assoc, Nat.add_comm 1] using hT', fun hb => ?_, fun hb fB => ?_⟩
      · rw [Erlang.lists.«foldl_1/3».eq_def]
        simp only [Term.list, List.map] at r₁ ⊢
        simp at step
        simp [step, r₁]
      · rw [bF' hb, bF hb]; rfl
      · obtain ⟨fba, lba, sba⟩ := bT hb
        obtain ⟨fB', lB', sB'⟩ := bT' hb fun b mb => by
          rcases List.mem_append.mp mb with mb | mb
          · exact mfield_lvl mono hjB (fba b mb).1
          · exact fB b mb
        refine ⟨fB', by simp at lB' ⊢; omega, fun w => ?_⟩
        rw [sB']
        simp only [List.mem_append, List.mem_cons]
        constructor
        · rintro (⟨b, mb | mb, hb'⟩ | ⟨a', ma, h⟩)
          · exact Or.inr ⟨a, Or.inl rfl, (sba w).mp ⟨b, mb, hb'⟩⟩
          · exact Or.inl ⟨b, mb, hb'⟩
          · exact Or.inr ⟨a', Or.inr ma, h⟩
        · rintro (⟨b, mb, hb'⟩ | ⟨a', rfl | ma, h⟩)
          · exact Or.inl ⟨b, Or.inr mb, hb'⟩
          · obtain ⟨b, mb, hb'⟩ := (sba w).mpr h; exact Or.inl ⟨b, Or.inl mb, hb'⟩
          · exact Or.inr ⟨a', ma, h⟩
  intro ks Bs f T Er j hT hcj hj
  obtain ⟨B', f', T', Er', r₁, hT', bF', bT'⟩ := loop ks Bs f T Er j hT hcj hj
  refine ⟨B', f', T', Er', ?_, hT', bF', bT'⟩
  rcases hmd with rfl | rfl | rfl
  all_goals
    simp [Elixir.Module.Types.Descr.«map_update_named_keys/8», Erlang.erlang.«element/2», Erlang.erlang.«==/2»,
      Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2», Lynx.Except.orElse, boolAtom]
    rcases ks with _ | ⟨k, t⟩
    · simp [Term.list, Erlang.lists.«foldl_1/3»] at r₁ ⊢
      simpa [boolAtom] using r₁
    · simp only [Term.list, List.map] at r₁ ⊢; rw [Erlang.lists.«foldl_1/3».eq_def] at r₁; simpa [boolAtom] using r₁

end

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4))
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S) (inB : ∀ {a}, B a → F 0 a)
  (cv : ∀ {x}, MField B x → ∀ w, denMF B den x w = denMF Ty den x w)
  (subcB : ∀ {a b}, B a → B b → (∀ v, den a v → den b v) → ∀ m, K ≤ m →
    Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (.atom "true"))
include ob mz obT mono sub fT fN ops inB cv subcB

omit subcB in
/-- The named keys of `map_update_static_dnf/6` deleting a key, asking for the old values, over the levels: the required
atoms are deleted, and no optional ones. -/
theorem named_tail_delBW {n : Nat} (hn : K + 4 ≤ n) {md : String} (hmd : Mode md) (st : Bool)
    (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w)
    (A : List String) (Bl : List Term) (fBl : ∀ b ∈ Bl, MField (F (updMapsLvlBW lines)) b) (fl : Bool) {T₁ : Term}
    {c : Nat} (hT₁ : F c T₁)
    (hlv : fcost lines ≤ c ∧ c + A.length ≤ M ∧ updMapsLvlBW lines + Bl.length + 2 * A.length ≤ M)
    (errs : Term) (bd : Term) (hbd : bd = .atom "true" ∨ bd = .atom "false") :
    ∃ (T' Er' : Term) (f' : Bool) (B' : List Term),
      Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6)) (.tuple #[T₁, Term.list Bl, errs, boolAtom fl])
        (Term.list lines) (Term.list (A.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "true") (boolAtom st)
        (.atom "true") (.atom "true") = .ok (.tuple #[T', Term.list B', Er', boolAtom f']) ∧
      Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6)) (.tuple #[T', Term.list B', Er', boolAtom f'])
        (Term.list lines) .nil (cOp (.map []) Bool.true md) (.atom "false") (boolAtom st) (.atom "true") bd =
        .ok (.tuple #[T', Term.list B', Er', boolAtom f']) ∧
      ((∀ b ∈ B', MField (F (updMapsLvlBW lines)) b) ∧ updMapsLvlBW lines + B'.length ≤ M) ∧
      ∀ w, (∃ b ∈ B', denMF Ty den b w = Bool.true) ↔ (∃ b ∈ Bl, denMF Ty den b w = Bool.true) ∨
        ∃ a ∈ A, DelAt (fun u => ∃ L ∈ lines, InMLine den L u) md a w := by
  obtain ⟨hcl, hcM, hBM⟩ := hlv
  have hc : 2 * fcost lines ≤ M := by unfold updMapsLvlBW at hBM; omega
  obtain ⟨B', f', T', Er', e0, -, -, bT'⟩ := dg_named_delBW ob mz obT mono inB (fun h => sub (inB h)) sub
    (fun S i hi => (ops S i hi).toU) cv (fun hi hj c d => obT.resp (sub hi) (sub hj) c d) (n := n + 2) (by omega) hmd
    lines hl hc Bool.true Bool.true st (updMapsLvlBW lines) (by unfold updMapsLvlBW; omega) A Bl fl T₁ errs c hT₁ hcl hcM
  obtain ⟨fB', lB', sB'⟩ := bT' rfl fBl
  refine ⟨T', Er', f', B', by simpa using e0, ?_, ⟨fB', by omega⟩, sB'⟩
  rcases hbd with rfl | rfl <;> rcases hmd with rfl | rfl | rfl <;> cases st <;>
    simp [Elixir.Module.Types.Descr.«map_update_named_keys/8», Erlang.erlang.«element/2», Erlang.erlang.«==/2»,
      Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2», Lynx.Except.orElse]

omit subcB in
/-- The named keys of `map_update_static_dnf/6` deleting a key at the atoms outside a negated set, asking for the old
values, over the levels: nothing is built. -/
theorem named_tail_neg_delBW {n : Nat} (hn : K + 4 ≤ n) {md : String} (hmd : Mode md) (st : Bool)
    (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w)
    (ks : List String) (Bl : List Term) (fBl : ∀ b ∈ Bl, MField (F (updMapsLvlBW lines)) b) (fl : Bool) {T₁ : Term}
    {c : Nat} (hT₁ : F c T₁) (hlv : fcost lines ≤ c ∧ c + ks.length ≤ M ∧ updMapsLvlBW lines + Bl.length ≤ M)
    (errs : Term) :
    ∃ (T₂ Er₂ T' Er' : Term) (f₂ f' : Bool) (B₂ : List Term),
      Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6)) (.tuple #[T₁, Term.list Bl, errs, boolAtom fl])
        (Term.list lines) (Term.list []) (cOp (.map []) Bool.true md) (.atom "true") (boolAtom st) (.atom "true")
        (.atom "true") = .ok (.tuple #[T₂, Term.list B₂, Er₂, boolAtom f₂]) ∧
      Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6)) (.tuple #[T₂, Term.list B₂, Er₂, boolAtom f₂])
        (Term.list lines) (Term.list (ks.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "false") (boolAtom st)
        (.atom "true") (.atom "false") = .ok (.tuple #[T', Term.list B₂, Er', boolAtom f']) ∧
      ((∀ b ∈ B₂, MField (F (updMapsLvlBW lines)) b) ∧ updMapsLvlBW lines + B₂.length ≤ M) ∧
      ∀ w, (∃ b ∈ B₂, denMF Ty den b w = Bool.true) ↔ ∃ b ∈ Bl, denMF Ty den b w = Bool.true := by
  obtain ⟨hcl, hcM, hBM⟩ := hlv
  have hc : 2 * fcost lines ≤ M := by unfold updMapsLvlBW at hBM; omega
  obtain ⟨B₂, f₂, T₂, Er₂, e0, hT₂, -, bT₂⟩ := dg_named_delBW ob mz obT mono inB (fun h => sub (inB h)) sub
    (fun S i hi => (ops S i hi).toU) cv (fun hi hj c d => obT.resp (sub hi) (sub hj) c d) (n := n + 2) (by omega) hmd
    lines hl hc Bool.true Bool.true st (updMapsLvlBW lines) (by unfold updMapsLvlBW; omega) [] Bl fl T₁ errs c hT₁ hcl
    (by simp; omega)
  obtain ⟨fB₂, lB₂, sB₂⟩ := bT₂ rfl fBl
  obtain ⟨B', f', T', Er', e1, -, bF', -⟩ := dg_named_delBW ob mz obT mono inB (fun h => sub (inB h)) sub
    (fun S i hi => (ops S i hi).toU) cv (fun hi hj c d => obT.resp (sub hi) (sub hj) c d) (n := n + 2) (by omega) hmd
    lines hl hc Bool.false Bool.false st (updMapsLvlBW lines) (by unfold updMapsLvlBW; omega) ks B₂ f₂ T₂ Er₂
    (c + ([] : List String).length) hT₂ (by simp; omega) (by simp; omega)
  obtain rfl := bF' rfl
  exact ⟨T₂, Er₂, T', Er', f₂, f', B', by simpa using e0, by simpa using e1, ⟨fB₂, by simp at lB₂; omega⟩,
    fun w => by rw [sB₂]; simp⟩

/-- `map_update_static_dnf/6` deleting a key at a finite set of atoms and some kinds, asking for the old values. -/
theorem upd_dnf_nil_delBW {n : Nat} (hn : K + 4 ≤ n) {md : String} (hmd : Mode md) (st : Bool)
    (bdd : Term) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (_hne : lines ≠ []) (A : List String)
    (Ds : List String) (hDs : ∀ s ∈ Ds, s ∈ domainKinds) (hna : "atom" ∉ Ds)
    (hM : updLvlBW lines A.length Ds.length 0 ≤ M) :
    ∃ T Y er f, Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
        (splitT (A.map Term.atom) (.atom "nil") (Ds.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "true")
        (boolAtom st) = .ok (.tuple #[T, Y, er, f]) ∧
      ∃ Dm : List String, (∀ d, d ∈ Dm ↔ d ∈ Ds ∧ (md ≠ "reject" ∨
          KindHeld (fun u => ∃ L ∈ lines, InMLine den L u) d)) ∧
        MapsY Ty den Y (UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) A (.atom "nil") Dm md) := by
  classical
  have hmd₀ := hmd
  have m₂ : Erlang.erlang.«++/2» (Term.list (A.map Term.atom)) .nil = .ok (Term.list (A.map Term.atom)) := by
    simpa using append_list (A.map Term.atom) []
  have m₃ : Erlang.erlang.«++/2» (Term.list (Ds.map Term.atom)) .nil = .ok (Term.list (Ds.map Term.atom)) := by
    simpa using append_list (Ds.map Term.atom) []
  have e00 : ∀ L : List Term, List.foldl (fun acc y => List.eraseP (fun x => decide (compareExact (x.fuel y) x y = .eq)) acc)
      ([] : List Term) L = [] := fun L => by induction L <;> simp_all
  have mm : Erlang.erlang.«--/2» .nil (Term.list (A.map Term.atom)) = .ok .nil := by
    simp [Erlang.erlang.«--/2», Term.properList?, e00, Term.list]
  obtain ⟨c, hc⟩ := any_named_okUG ob mz obT mono sub fT fN ops inB (n := n) (by omega) lines hl (by unfold updLvlBW updMapsLvlBW at hM; omega) (A ++ [])
  have hcb : (D (n + 5)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
      #[Term.list lines, .nil, Term.list (A.map Term.atom)]) #[] = .ok (boolAtom c) := by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_static_dnf/6-fun-0-/0».pure]
    simp only [Elixir.Module.Types.Descr.«-map_update_static_dnf/6-fun-0-/3», m₂, Lynx.Except.ok_bind]
    simpa using hc
  obtain ⟨f₁, val₁, mis₁, T₁, r₁, hT₁, sT₁, -, mD₁, vD₁, vf₁⟩ := upd_domains2BW obT mono sub fT fN ops inB (n := n + 2) (by omega) lines
    (fun L mL => (hl L mL).1) _ ⟨c, hcb⟩ Ds (fN (fcost lines)) (len_le_fcost (fun L mL => (hl L mL).1)) (by unfold updLvlBW updMapsLvlBW at hM; omega)
  obtain ⟨errs, rE⟩ := domain_errors_ok (n + 5) mis₁ fun d md => by
    obtain ⟨s, ms, rfl⟩ := mD₁ d md; exact ⟨s, hDs s ms, rfl⟩
  have r₁' : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (n + 6)) (Term.list lines)
      (Term.list (Ds.map Term.atom)) (.map []) (.atom "true") (.function false "Elixir.Module.Types.Descr"
        "-map_update_static_dnf/6-fun-0-" 0 #[Term.list lines, .nil, Term.list (A.map Term.atom)]) =
      .ok (.tuple #[boolAtom f₁, Term.list val₁, Term.list mis₁, T₁]) := r₁
  have r₂' : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (n + 6)) (Term.list lines) .nil T₁ (.atom "true")
      (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
        #[Term.list lines, .nil, Term.list (A.map Term.atom)]) =
      .ok (.tuple #[.atom "false", .nil, .nil, T₁]) := by
    simp [Elixir.Module.Types.Descr.«map_update_get_domains/5», Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]
  have rE' : Erlang.lists.«map/2» (D (n + 6))
      (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list mis₁) =
      .ok (Term.list errs) := rE
  have mv : Erlang.erlang.«++/2» (Term.list val₁) .nil = .ok (Term.list val₁) := by
    simpa using append_list val₁ []
  have a0 : Erlang.erlang.«++/2» (Term.list ([] : List Term)) .nil = .ok .nil := by
    simp [Erlang.erlang.«++/2»]
  have hl' : ∀ L ∈ lines, MLine B L := fun L mL => (hl L mL).1
  unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
  by_cases hrej : md = "reject"
  · subst hrej
    simp [splitT, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, Erlang.erlang.«not/1»,
      mv, r₁', r₂', rE', Elixir.Module.Types.Descr.«map_keys_from_negated_set/2», Erlang.erlang.«--/2»,
      Term.properList?, e00, a0]
    have hA1 : ∀ d ∈ val₁, ∃ s ∈ domainKinds, d = .atom s := fun d md => by
      obtain ⟨s, ms, rfl, -⟩ := (vD₁ d).mp md; exact ⟨s, hDs s ms, rfl⟩
    obtain ⟨Ks, rKs, mKs, ndKs, subKs, -⟩ := kinds_usort val₁ hA1
    have memKs : ∀ d, d ∈ Ks ↔ d ∈ Ds ∧ ("reject" ≠ "reject" ∨
        KindHeld (fun u => ∃ L ∈ lines, InMLine den L u) d) := fun d => by
      rw [mKs, vD₁]
      constructor
      · rintro ⟨s, ms, e, h⟩
        cases e
        exact ⟨ms, Or.inr ((kind_held_neBW ob hl (hDs d ms) (fun e => hna (e ▸ ms))).mpr h)⟩
      · rintro ⟨ms, (h | h)⟩
        · exact absurd rfl h
        · exact ⟨d, ms, rfl, (kind_held_neBW ob hl (hDs d ms) (fun e => hna (e ▸ ms))).mp h⟩
    by_cases v0 : val₁ = []
    · subst v0
      have Ks0 : Ks = [] := by
        cases Ks with
        | nil => rfl
        | cons k _ => exact absurd ((mKs k).mp List.mem_cons_self) (by simp)
      subst Ks0
      simp [Term.list, boolAtom, Lynx.Except.orElse, Lynx.Term.compare_self]
      obtain ⟨T', Er', f', B', rN1, rN2, fB', sB'⟩ := named_tail_delBW (st := st) ob mz obT mono sub fT fN ops inB cv hn hmd lines hl A [] (by simp) f₁
        hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs) (.atom "true") (Or.inl rfl)
      have sem : ∀ w, ((∃ b ∈ ([] : List Term), denMF Ty den b w = Bool.true) ∨
          ∃ a ∈ A, DelAt (fun u => ∃ L ∈ lines, InMLine den L u) "reject" a w) ↔
          UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) A (.atom "nil") [] "reject" w := by
        intro w; simp [UpdSemD]
      obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (fun w => (sB' w).trans (sem w))
      simp only [Term.list] at rN1
      rcases hr with ⟨rfl, emp⟩ | ⟨bot, fr, sr⟩
      · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, [], fun d => by simpa using memKs d, Or.inl ⟨rfl, emp⟩⟩
        cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [rN1, rN2, rr]
      · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, [], fun d => by simpa using memKs d, Or.inr ⟨r, rfl, fr, sr⟩⟩
        cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [rN1, rN2, rr] <;> split <;> simp_all
    · have f1 : f₁ = Bool.true := vf₁ v0
      subst f1
      obtain ⟨d0, md0⟩ := List.exists_mem_of_ne_nil val₁ v0
      obtain ⟨s0, -, rfl⟩ := hA1 d0 md0
      have KsNe : Ks ≠ [] := fun e => by have := (mKs s0).mpr md0; rw [e] at this; cases this
      have hA' : "atom" ∉ Ks := fun m => hna ((memKs _).mp m).1
      obtain ⟨R, rW, mR⟩ := widen_run_genBW obT mono sub fT fN ops inB ob subcB (n := n + 1) (by omega) ob.none Bool.true hmd Ks hA' subKs lines hl' (by unfold updLvlBW updMapsLvlBW at hM; omega)
      have sW := wlg_semBW ob hl' (nt := .map []) Bool.true (Or.inl rfl) hmd hA' subKs KsNe
      have vne' : Term.list val₁ ≠ .nil := by
        cases val₁ with
        | nil => exact absurd rfl v0
        | cons _ _ => simp [Term.list]
      simp [vne', boolAtom, Lynx.Except.orElse, rKs, rW]
      have memKs' : ∀ d, d ∈ Ks ↔ d ∈ Ds ∧ KindHeld (fun u => ∃ L ∈ lines, InMLine den L u) d := fun d => by
        simpa using memKs d
      rcases mapsD_casesL mR with ⟨rfl, emp⟩ | ⟨c, neR, lc, fc, sc⟩
      · simp only [↓reduceIte]
        obtain ⟨T', Er', f', B', rN1, rN2, fB', sB'⟩ := named_tail_delBW (st := st) ob mz obT mono sub fT fN ops inB cv hn hmd lines hl A [] (by simp)
          Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs) (.atom "true") (Or.inl rfl)
        have sem : ∀ w, ((∃ b ∈ ([] : List Term), denMF Ty den b w = Bool.true) ∨
            ∃ a ∈ A, DelAt (fun u => ∃ L ∈ lines, InMLine den L u) "reject" a w) ↔
            UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) A (.atom "nil") Ks "reject" w := by
          intro w
          simp only [UpdSemD, List.not_mem_nil, false_and, exists_false, false_or, true_and, reduceCtorEq,
            or_false, ← sW]
          exact ⟨Or.inl, fun h => h.elim id fun ⟨_, h'⟩ => absurd h' (emp w)⟩
        obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (fun w => (sB' w).trans (sem w))
        simp only [Term.list] at rN1
        rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
        · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memKs', Or.inl ⟨rfl, emp'⟩⟩
          simp [boolAtom] at rN1 rN2 ⊢; simp [rN1, rN2, rr]
        · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memKs', Or.inr ⟨r, rfl, fr, sr⟩⟩
          simp [boolAtom] at rN1 rN2 ⊢; simp [rN1, rN2, rr]
      · simp only [neR, ↓reduceIte, getMapKeys_single, lc, Option.toList]
        obtain ⟨T', Er', f', B', rN1, rN2, fB', sB'⟩ := named_tail_delBW (st := st) ob mz obT mono sub fT fN ops inB cv hn hmd lines hl A [c]
          (by simpa using mfield_lvl mono (by unfold updMapsLvlBW; omega) fc) Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs) (.atom "true") (Or.inl rfl)
        have sem : ∀ w, ((∃ b ∈ [c], denMF Ty den b w = Bool.true) ∨
            ∃ a ∈ A, DelAt (fun u => ∃ L ∈ lines, InMLine den L u) "reject" a w) ↔
            UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) A (.atom "nil") Ks "reject" w := by
          intro w
          simp only [UpdSemD, List.mem_singleton, exists_eq_left, sc, sW, reduceCtorEq, false_and, exists_false,
            or_false, true_and, KsNe, ne_eq, not_false_eq_true]
          exact or_comm
        obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (fun w => (sB' w).trans (sem w))
        rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
        · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memKs', Or.inl ⟨rfl, emp'⟩⟩
          simp [boolAtom] at rN1 rN2 ⊢; simp [Term.list] at rN1; simp [rN1, rN2, rr]
        · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memKs', Or.inr ⟨r, rfl, fr, sr⟩⟩
          simp [boolAtom] at rN1 rN2 ⊢; simp [Term.list] at rN1; simp [rN1, rN2, rr]
  · have hacc : md = "force" ∨ md = "keep" := by rcases hmd with h | h | h <;> simp_all
    obtain ⟨Ks, rKs, mKs, ndKs, subKs, -⟩ := kinds_usort (Ds.map Term.atom) fun d md => by
      obtain ⟨s, ms, rfl⟩ := List.mem_map.mp md; exact ⟨s, hDs s ms, rfl⟩
    have memKs : ∀ d, d ∈ Ks ↔ d ∈ Ds := fun d => by rw [mKs]; simp
    have memKs' : ∀ d, d ∈ Ks ↔ d ∈ Ds ∧ (md ≠ "reject" ∨
        KindHeld (fun u => ∃ L ∈ lines, InMLine den L u) d) := fun d => by simpa [hrej] using memKs d
    rcases hacc with rfl | rfl
    · simp [splitT, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, Erlang.erlang.«not/1», m₃,
        r₁', r₂', rE', Elixir.Module.Types.Descr.«map_keys_from_negated_set/2», Erlang.erlang.«--/2»,
        Term.properList?, e00, a0, Lynx.Except.andAlso]
      by_cases d0 : Ds = []
      · subst d0
        have Ks0 : Ks = [] := by
          cases Ks with
          | nil => rfl
          | cons k _ => exact absurd ((memKs k).mp List.mem_cons_self) (by simp)
        subst Ks0
        obtain ⟨T', Er', f', B', rN1, rN2, fB', sB'⟩ := named_tail_delBW (st := st) ob mz obT mono sub fT fN ops inB cv hn hmd lines hl A [] (by simp) f₁
          hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs) (.atom "true") (Or.inl rfl)
        have sem : ∀ w, ((∃ b ∈ ([] : List Term), denMF Ty den b w = Bool.true) ∨
            ∃ a ∈ A, DelAt (fun u => ∃ L ∈ lines, InMLine den L u) "force" a w) ↔
            UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) A (.atom "nil") [] "force" w := by
          intro w; simp [UpdSemD]
        obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (fun w => (sB' w).trans (sem w))
        simp only [Term.list] at rN1
        rcases hr with ⟨rfl, emp⟩ | ⟨bot, fr, sr⟩
        · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, [], fun d => by simp, Or.inl ⟨rfl, emp⟩⟩
          cases f₁ <;> simp [Term.list, boolAtom, Lynx.Except.orElse, Lynx.Term.compare_self] at rN1 rN2 ⊢ <;>
            simp [rN1, rN2, rr]
        · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, [], fun d => by simp,
            Or.inr ⟨r, rfl, fr, sr⟩⟩
          cases f₁ <;> simp [Term.list, boolAtom, Lynx.Except.orElse, Lynx.Term.compare_self] at rN1 rN2 ⊢ <;>
            simp [rN1, rN2, rr]
      · have KsNe : Ks ≠ [] := fun e => by
          obtain ⟨d, md⟩ := List.exists_mem_of_ne_nil Ds d0
          have := (memKs d).mpr md; rw [e] at this; cases this
        have hA' : "atom" ∉ Ks := fun m => hna ((memKs _).mp m)
        obtain ⟨R, rW, mR⟩ := widen_run_genBW obT mono sub fT fN ops inB ob subcB (n := n + 1) (by omega) ob.none Bool.true hmd Ks hA' subKs lines hl' (by unfold updLvlBW updMapsLvlBW at hM; omega)
        have sW := wlg_semBW ob hl' (nt := .map []) Bool.true (Or.inl rfl) hmd hA' subKs KsNe
        have dne' : Term.list (Ds.map Term.atom) ≠ .nil := by
          cases Ds with
          | nil => exact absurd rfl d0
          | cons _ _ => simp [Term.list]
        rcases mapsD_casesL mR with ⟨rfl, emp⟩ | ⟨c, neR, lc, fc, sc⟩
        · obtain ⟨T', Er', f', B', rN1, rN2, fB', sB'⟩ := named_tail_delBW (st := st) ob mz obT mono sub fT fN ops inB cv hn hmd lines hl A [] (by simp)
            Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs) (.atom "true") (Or.inl rfl)
          have sem : ∀ w, ((∃ b ∈ ([] : List Term), denMF Ty den b w = Bool.true) ∨
              ∃ a ∈ A, DelAt (fun u => ∃ L ∈ lines, InMLine den L u) "force" a w) ↔
              UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) A (.atom "nil") Ks "force" w := by
            intro w
            simp only [UpdSemD, List.not_mem_nil, false_and, exists_false, false_or, true_and, reduceCtorEq,
              or_false, ← sW]
            exact ⟨Or.inl, fun h => h.elim id fun ⟨_, h'⟩ => absurd h' (emp w)⟩
          obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (fun w => (sB' w).trans (sem w))
          simp only [Term.list] at rN1
          rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
          · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inl ⟨rfl, emp'⟩⟩
            cases f₁ <;> simp [dne', boolAtom, Lynx.Except.orElse, rKs, rW] at rN1 rN2 ⊢ <;>
              simp [rN1, rN2, rr]
          · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inr ⟨r, rfl, fr, sr⟩⟩
            cases f₁ <;> simp [dne', boolAtom, Lynx.Except.orElse, rKs, rW] at rN1 rN2 ⊢ <;>
              simp [rN1, rN2, rr]
        · obtain ⟨T', Er', f', B', rN1, rN2, fB', sB'⟩ := named_tail_delBW (st := st) ob mz obT mono sub fT fN ops inB cv hn hmd lines hl A [c]
            (by simpa using mfield_lvl mono (by unfold updMapsLvlBW; omega) fc) Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs) (.atom "true") (Or.inl rfl)
          have sem : ∀ w, ((∃ b ∈ [c], denMF Ty den b w = Bool.true) ∨
              ∃ a ∈ A, DelAt (fun u => ∃ L ∈ lines, InMLine den L u) "force" a w) ↔
              UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) A (.atom "nil") Ks "force" w := by
            intro w
            simp only [UpdSemD, List.mem_singleton, exists_eq_left, sc, sW, reduceCtorEq, false_and, exists_false,
              or_false, true_and, KsNe, ne_eq, not_false_eq_true]
            exact or_comm
          obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (fun w => (sB' w).trans (sem w))
          rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
          · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inl ⟨rfl, emp'⟩⟩
            cases f₁ <;> simp [dne', boolAtom, Lynx.Except.orElse, rKs, rW, neR,
              getMapKeys_single, lc, Option.toList] at rN1 rN2 ⊢ <;> simp [Term.list] at rN1 <;> simp [rN1, rN2, rr]
          · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inr ⟨r, rfl, fr, sr⟩⟩
            cases f₁ <;> simp [dne', boolAtom, Lynx.Except.orElse, rKs, rW, neR,
              getMapKeys_single, lc, Option.toList] at rN1 rN2 ⊢ <;> simp [Term.list] at rN1 <;> simp [rN1, rN2, rr]

    · simp [splitT, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, m₃,
        r₁', r₂', rE', Elixir.Module.Types.Descr.«map_keys_from_negated_set/2», Erlang.erlang.«--/2»,
        Term.properList?, e00, a0, Lynx.Except.andAlso]
      by_cases d0 : Ds = []
      · subst d0
        have Ks0 : Ks = [] := by
          cases Ks with
          | nil => rfl
          | cons k _ => exact absurd ((memKs k).mp List.mem_cons_self) (by simp)
        subst Ks0
        obtain ⟨T', Er', f', B', rN1, rN2, fB', sB'⟩ := named_tail_delBW (st := st) ob mz obT mono sub fT fN ops inB cv hn hmd lines hl A [] (by simp) f₁
          hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs) (.atom "true") (Or.inl rfl)
        have sem : ∀ w, ((∃ b ∈ ([] : List Term), denMF Ty den b w = Bool.true) ∨
            ∃ a ∈ A, DelAt (fun u => ∃ L ∈ lines, InMLine den L u) "keep" a w) ↔
            UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) A (.atom "nil") [] "keep" w := by
          intro w; simp [UpdSemD]
        obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (fun w => (sB' w).trans (sem w))
        simp only [Term.list] at rN1
        rcases hr with ⟨rfl, emp⟩ | ⟨bot, fr, sr⟩
        · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, [], fun d => by simp, Or.inl ⟨rfl, emp⟩⟩
          cases f₁ <;> simp [Term.list, boolAtom, Lynx.Except.orElse, Lynx.Term.compare_self] at rN1 rN2 ⊢ <;>
            simp [rN1, rN2, rr]
        · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, [], fun d => by simp,
            Or.inr ⟨r, rfl, fr, sr⟩⟩
          cases f₁ <;> simp [Term.list, boolAtom, Lynx.Except.orElse, Lynx.Term.compare_self] at rN1 rN2 ⊢ <;>
            simp [rN1, rN2, rr]
      · have KsNe : Ks ≠ [] := fun e => by
          obtain ⟨d, md⟩ := List.exists_mem_of_ne_nil Ds d0
          have := (memKs d).mpr md; rw [e] at this; cases this
        have hA' : "atom" ∉ Ks := fun m => hna ((memKs _).mp m)
        obtain ⟨R, rW, mR⟩ := widen_run_genBW obT mono sub fT fN ops inB ob subcB (n := n + 1) (by omega) ob.none Bool.true hmd Ks hA' subKs lines hl' (by unfold updLvlBW updMapsLvlBW at hM; omega)
        have sW := wlg_semBW ob hl' (nt := .map []) Bool.true (Or.inl rfl) hmd hA' subKs KsNe
        have dne' : Term.list (Ds.map Term.atom) ≠ .nil := by
          cases Ds with
          | nil => exact absurd rfl d0
          | cons _ _ => simp [Term.list]
        rcases mapsD_casesL mR with ⟨rfl, emp⟩ | ⟨c, neR, lc, fc, sc⟩
        · obtain ⟨T', Er', f', B', rN1, rN2, fB', sB'⟩ := named_tail_delBW (st := st) ob mz obT mono sub fT fN ops inB cv hn hmd lines hl A [] (by simp)
            f₁ hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs) (.atom "true") (Or.inl rfl)
          have sem : ∀ w, ((∃ b ∈ ([] : List Term), denMF Ty den b w = Bool.true) ∨
              ∃ a ∈ A, DelAt (fun u => ∃ L ∈ lines, InMLine den L u) "keep" a w) ↔
              UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) A (.atom "nil") Ks "keep" w := by
            intro w
            simp only [UpdSemD, List.not_mem_nil, false_and, exists_false, false_or, true_and, reduceCtorEq,
              or_false, ← sW]
            exact ⟨Or.inl, fun h => h.elim id fun ⟨_, h'⟩ => absurd h' (emp w)⟩
          obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (fun w => (sB' w).trans (sem w))
          simp only [Term.list] at rN1
          rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
          · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inl ⟨rfl, emp'⟩⟩
            cases f₁ <;> simp [dne', boolAtom, Lynx.Except.orElse, rKs, rW] at rN1 rN2 ⊢ <;>
              simp [rN1, rN2, rr]
          · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inr ⟨r, rfl, fr, sr⟩⟩
            cases f₁ <;> simp [dne', boolAtom, Lynx.Except.orElse, rKs, rW] at rN1 rN2 ⊢ <;>
              simp [rN1, rN2, rr]
        · obtain ⟨T', Er', f', B', rN1, rN2, fB', sB'⟩ := named_tail_delBW (st := st) ob mz obT mono sub fT fN ops inB cv hn hmd lines hl A [c]
            (by simpa using mfield_lvl mono (by unfold updMapsLvlBW; omega) fc) f₁ hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs) (.atom "true") (Or.inl rfl)
          have sem : ∀ w, ((∃ b ∈ [c], denMF Ty den b w = Bool.true) ∨
              ∃ a ∈ A, DelAt (fun u => ∃ L ∈ lines, InMLine den L u) "keep" a w) ↔
              UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) A (.atom "nil") Ks "keep" w := by
            intro w
            simp only [UpdSemD, List.mem_singleton, exists_eq_left, sc, sW, reduceCtorEq, false_and, exists_false,
              or_false, true_and, KsNe, ne_eq, not_false_eq_true]
            exact or_comm
          obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (fun w => (sB' w).trans (sem w))
          rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
          · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inl ⟨rfl, emp'⟩⟩
            cases f₁ <;> simp [dne', boolAtom, Lynx.Except.orElse, rKs, rW, neR,
              getMapKeys_single, lc, Option.toList] at rN1 rN2 ⊢ <;> simp [Term.list] at rN1 <;> simp [rN1, rN2, rr]
          · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inr ⟨r, rfl, fr, sr⟩⟩
            cases f₁ <;> simp [dne', boolAtom, Lynx.Except.orElse, rKs, rW, neR,
              getMapKeys_single, lc, Option.toList] at rN1 rN2 ⊢ <;> simp [Term.list] at rN1 <;> simp [rN1, rN2, rr]

/-- `map_update_static_dnf/6` deleting a key at the atoms outside a negated set and some kinds, asking for the old
values. -/
theorem upd_dnf_neg_delBW {n : Nat} (hn : K + 4 ≤ n) {md : String} (hmd : Mode md) (st : Bool)
    (bdd : Term) (fbd : MField B bdd)
    (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hne : lines ≠ [])
    (sbd : ∀ w, denMF Ty den bdd w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w) (N : List (Term × Term))
    (hNa : ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) (ks : List String)
    (hR : Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) (.map N) bdd =
      .ok (Term.list (ks.map Term.atom)))
    (hks : ∀ s ∈ ks, mapLookup N (.atom s) = none)
    (lnKS : ∀ L ∈ lines, ∀ s, LineNames L s → mapLookup N (.atom s) ≠ none ∨ s ∈ ks)
    (Ds : List String) (hDs : ∀ s ∈ Ds, s ∈ domainKinds) (hat : "atom" ∈ Ds)
    (hM : updLvlBW lines 0 Ds.length ks.length ≤ M) :
    ∃ T Y er f, Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
        (splitT [] (.map N) (Ds.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "true") (boolAtom st) =
        .ok (.tuple #[T, Y, er, f]) ∧
      ∃ Dm : List String, (∀ d, d ∈ Dm ↔ d ∈ Ds ∧ (md ≠ "reject" ∨
          KindHeld (fun u => ∃ L ∈ lines, InMLine den L u) d)) ∧
        MapsY Ty den Y (UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Dm md) := by
  classical
  have keysN := setStrs_keys hNa
  obtain ⟨R', rR', -, mR'⟩ := usort_atoms (ks.map Term.atom ++ (setStrs N).map Term.atom) (fun k mk => by
    rcases List.mem_append.mp mk with mk | mk <;> obtain ⟨s, -, rfl⟩ := List.mem_map.mp mk <;> exact ⟨s, rfl⟩)
  obtain ⟨AK, rfl⟩ : ∃ AK : List String, R' = AK.map Term.atom := by
    have aR : ∀ r ∈ R', ∃ s, r = .atom s := fun r mr => by
      rcases List.mem_append.mp ((mR' r).mp mr) with mk | mk <;> obtain ⟨s, -, rfl⟩ := List.mem_map.mp mk <;>
        exact ⟨s, rfl⟩
    clear rR' mR'
    induction R' with
    | nil => exact ⟨[], rfl⟩
    | cons r rs ih =>
      obtain ⟨s, rfl⟩ := aR r List.mem_cons_self
      obtain ⟨B, rfl⟩ := ih fun x mx => aR x (List.mem_cons_of_mem _ mx)
      exact ⟨s :: B, rfl⟩
  have hAK : ∀ s, s ∈ AK ↔ s ∈ ks ∨ s ∈ setStrs N := fun s => by
    have := mR' (.atom s); simp at this; exact this
  have m₃ : Erlang.erlang.«++/2» (Term.list (Ds.map Term.atom)) .nil = .ok (Term.list (Ds.map Term.atom)) := by
    simpa using append_list (Ds.map Term.atom) []
  have mk0 : Erlang.erlang.«++/2» (Term.list (ks.map Term.atom)) .nil = .ok (Term.list (ks.map Term.atom)) := by
    simpa using append_list (ks.map Term.atom) []
  have e00 : ∀ L : List Term, List.foldl (fun acc y => List.eraseP (fun x => decide (compareExact (x.fuel y) x y = .eq)) acc)
      ([] : List Term) L = [] := fun L => by induction L <;> simp_all
  have a0 : Erlang.erlang.«++/2» (Term.list ([] : List Term)) .nil = .ok .nil := by
    simp [Erlang.erlang.«++/2»]
  obtain ⟨c, hc⟩ := any_named_okUG ob mz obT mono sub fT fN ops inB (n := n) (by omega) lines hl (by unfold updLvlBW updMapsLvlBW at hM; omega) ([] ++ ks)
  have hcb : (D (n + 5)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
      #[Term.list lines, Term.list (ks.map Term.atom), .nil]) #[] = .ok (boolAtom c) := by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_static_dnf/6-fun-0-/0».pure]
    simp only [Elixir.Module.Types.Descr.«-map_update_static_dnf/6-fun-0-/3»]
    simpa [Erlang.erlang.«++/2»] using hc
  obtain ⟨f₁, val₁, mis₁, T₁, r₁, hT₁, sT₁, -, mD₁, vD₁, vf₁⟩ := upd_domains2BW obT mono sub fT fN ops inB (n := n + 2) (by omega) lines
    (fun L mL => (hl L mL).1) _ ⟨c, hcb⟩ Ds (fN (fcost lines)) (len_le_fcost (fun L mL => (hl L mL).1)) (by unfold updLvlBW updMapsLvlBW at hM; omega)
  obtain ⟨errs, rE⟩ := domain_errors_ok (n + 5) mis₁ fun d md => by
    obtain ⟨s, ms, rfl⟩ := mD₁ d md; exact ⟨s, hDs s ms, rfl⟩
  have r₁' : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (n + 6)) (Term.list lines)
      (Term.list (Ds.map Term.atom)) (.map []) (.atom "true") (.function false "Elixir.Module.Types.Descr"
        "-map_update_static_dnf/6-fun-0-" 0 #[Term.list lines, Term.list (ks.map Term.atom), .nil]) =
      .ok (.tuple #[boolAtom f₁, Term.list val₁, Term.list mis₁, T₁]) := r₁
  have r₂' : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (n + 6)) (Term.list lines) .nil T₁ (.atom "true")
      (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
        #[Term.list lines, Term.list (ks.map Term.atom), .nil]) =
      .ok (.tuple #[.atom "false", .nil, .nil, T₁]) := by
    simp [Elixir.Module.Types.Descr.«map_update_get_domains/5», Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]
  have rE' : Erlang.lists.«map/2» (D (n + 6))
      (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list mis₁) =
      .ok (Term.list errs) := rE
  have mv : Erlang.erlang.«++/2» (Term.list val₁) .nil = .ok (Term.list val₁) := by
    simpa using append_list val₁ []
  unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
  rcases hmd with rfl | rfl | rfl
  · simp [splitT, hR, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, Erlang.erlang.«not/1», m₃,
      r₁', r₂', rE', Erlang.erlang.«--/2», Term.properList?, mk0, Erlang.sets.«to_list/1»,
      Erlang.maps.«keys/1», keysN, append_list, rR', Lynx.Except.andAlso]
    have hks' : ∀ s ∈ ks, s ∉ setStrs N := fun s m h => setStrs_mem.mp h (hks s m)
    have lnKS' : ∀ L ∈ lines, ∀ s, LineNames L s → s ∈ setStrs N ∨ s ∈ ks := fun L mL s h =>
      (lnKS L mL s h).imp setStrs_mem.mpr id
    have hl' : ∀ L ∈ lines, MLine B L := fun L mL => (hl L mL).1
    obtain ⟨Ks, rKs, mKs, ndKs, subKs, lenKs⟩ := kinds_usort (Ds.map Term.atom) fun d md => by
      obtain ⟨s, ms, rfl⟩ := List.mem_map.mp md; exact ⟨s, hDs s ms, rfl⟩
    have memK0 : ∀ d, d ∈ Ks ↔ d ∈ Ds := fun d => by rw [mKs]; simp
    have aK : "atom" ∈ Ks := (memK0 _).mpr hat
    have dne' : Term.list (Ds.map Term.atom) ≠ .nil := by
      cases Ds with
      | nil => simp at hat
      | cons _ _ => simp [Term.list]
    have o1 : Lynx.Except.orElse (Except.ok (boolAtom f₁)) (Except.ok (.atom "true")) Bool.true = .ok (.atom "true") := by
      cases f₁ <;> rfl
    have o2 : Lynx.Except.orElse (Except.ok (boolAtom f₁)) (Except.ok (.atom "false")) Bool.true = .ok (boolAtom f₁) := by
      cases f₁ <;> rfl
    have lenK : Erlang.erlang.«length/1» (Term.list (Ks.map Term.atom)) = .ok (.integer (Ks.length : Int)) := by
      simpa using length_list (Ks.map Term.atom)
    have fullI : Ks.length = 12 ↔ FullK Ks := by
      rw [lenKs]
      exact ⟨fun h d md => (mKs d).mpr (h d md), fun h d md => (mKs d).mp (h d md)⟩
    have semAll : ∀ (Bx Ws : List String) (SB SW : MW V → Prop),
        (∀ w, SB w ↔ BoxSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) (.map []) Bool.true "force"
          Bx w) →
        (∀ w, SW w ↔ Ws ≠ [] ∧ WRes den (fun u => ∃ L ∈ lines, InMLine den L u) (.map []) "force" Ws w) →
        ((FullK Ks ∧ Bx = Ks ∧ Ws = []) ∨ (¬FullK Ks ∧ Bx = Ks.filter (· = "atom") ∧ Ws = Ks.filter (· ≠ "atom"))) →
        ∀ w, (SB w ∨ SW w) ↔ UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks "force" w := by
      intro Bx Ws SB SW hB hW hc w
      rw [hB, hW]
      rcases hc with ⟨hf, rfl, rfl⟩ | ⟨hf, rfl, rfl⟩
      · simp [UpdSemD, hf]
      · simp [UpdSemD, hf]
    -- The descr: the box, and the widened kinds.
    have hBox : ∀ Bx : List String, (∀ d ∈ Bx, d ∈ Ks) → (FullK Ks → Bx = Ks) →
        (¬FullK Ks → Bx = Ks.filter (· = "atom")) →
        ∃ X, Elixir.Module.Types.Descr.«map_update_box/6» (D (n + 6)) bdd (Term.list lines)
          (Term.list (ks.map Term.atom)) (Term.list (Bx.map Term.atom)) (cOp (.map []) Bool.true "force")
          (Term.list (AK.map Term.atom)) = .ok (.map X) ∧
        MapsDL (F (boxGLvlBW lines)) Ty den X (BoxSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) (.map []) Bool.true
          "force" Bx) := by
      intro Bx subX hf hnf
      have hAt : "atom" ∈ Bx ∨ ("force" = "reject" ∧ ∀ L ∈ lines, ∀ x, ¬LineTag den L "atom" x) := by
        by_cases ak : "atom" ∈ Ks
        · left
          by_cases full : FullK Ks
          · rw [hf full]; exact ak
          · rw [hnf full]; simp [ak]
        · exact absurd aK ak
      have hlen : Bx.length = 12 ↔ ∀ d ∈ domainKinds, d ∈ Bx := by
        by_cases full : FullK Ks
        · rw [hf full, fullI]; exact Iff.rfl
        · rw [hnf full]
          constructor
          · intro h
            have : (Ks.filter (· = "atom")).length ≤ 1 := by
              have nd := ndKs.filter (fun x => decide (x = "atom"))
              have all : ∀ x ∈ Ks.filter (· = "atom"), x = "atom" := fun x m => by
                simpa using (List.mem_filter.mp m).2
              generalize Ks.filter (· = "atom") = l at nd all
              match l, nd, all with
              | [], _, _ => simp
              | [_], _, _ => simp
              | x :: y :: t, nd, all =>
                exfalso
                have ex := all x List.mem_cons_self
                have ey := all y (List.mem_cons_of_mem _ List.mem_cons_self)
                exact (List.nodup_cons.mp nd).1 (by rw [ex, ← ey]; exact List.mem_cons_self)
            omega
          · intro h
            have := h "binary" (by simp [domainKinds])
            simp at this
      obtain ⟨X, rX, mX⟩ := box_partBW ob mz obT mono sub fT fN ops inB cv subcB lines (by unfold updLvlBW updMapsLvlBW at hM; omega) (n := n + 2) (by omega) bdd hl hne fbd sbd ob.none (Or.inr ⟨[], rfl⟩) Bool.true
        (Or.inl rfl) (setStrs N) ks AK hks' (fun s => hAK s) lnKS' Bx
        (fun d md => subKs d (subX d md)) hAt hlen
      refine ⟨X, ?_, mX⟩
      exact rX
    simp [dne', o1, o2, rKs, Erlang.erlang.«element/2», lenK,
      Lynx.Term.compare_integers]
    by_cases full : FullK Ks
    · have hL' : ((Ks.length : Int) = 12) := by have := fullI.mpr full; omega
      obtain ⟨Z, rZ, MZ⟩ := hBox Ks (fun d m => m) (fun _ => rfl) (fun h => absurd full h)
      have semZ : ∀ w, BoxSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) (.map []) Bool.true
          "force" Ks w ↔ UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks "force" w := fun w => by
        have := semAll Ks [] _ (fun _ => False) (fun w => Iff.rfl) (fun w => by simp) (Or.inl ⟨full, rfl, rfl⟩) w
        simpa using this
      simp [hL', rZ, Term.list]
      rcases mapsD_casesL MZ with ⟨rfl, emp⟩ | ⟨c, neZ, lc, fc, sc⟩
      · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_neg_delBW (st := st) ob mz obT mono sub fT fN ops inB cv hn (Or.inl rfl) lines hl
          ks [] (by simp) Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs)
        obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (S := UpdSemD den
          (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks "force") fun w => by
            rw [sB', ← semZ]; simp only [List.not_mem_nil, false_and, exists_false, false_iff]; exact emp w
        simp only [Term.list] at rN1
        rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
        · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inl ⟨rfl, emp'⟩⟩
          simp [boolAtom] at rN1 rN2 ⊢; simp [rN1, rN2, rr]
        · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inr ⟨r, rfl, fr, sr⟩⟩
          simp [boolAtom] at rN1 rN2 ⊢; simp [rN1, rN2, rr]
      · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_neg_delBW (st := st) ob mz obT mono sub fT fN ops inB cv hn (Or.inl rfl) lines hl
          ks [c] (by simpa using mfield_lvl mono (by unfold updMapsLvlBW; omega) fc) Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs)
        obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (S := UpdSemD den
          (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks "force") fun w => by
            rw [sB', ← semZ]; simp only [List.mem_singleton, exists_eq_left]; exact sc w
        rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
        · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inl ⟨rfl, emp'⟩⟩
          simp [boolAtom] at rN1 rN2 ⊢; simp [neZ, getMapKeys_single, lc, Option.toList]
          simp [Term.list] at rN1; simp [rN1, rN2, rr]
        · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inr ⟨r, rfl, fr, sr⟩⟩
          simp [boolAtom] at rN1 rN2 ⊢; simp [neZ, getMapKeys_single, lc, Option.toList]
          simp [Term.list] at rN1; simp [rN1, rN2, rr]

    · have hL' : ¬((Ks.length : Int) = 12) := by intro h; exact full (fullI.mp (by omega))
      have part := partition_atom (n + 5) Ks
      obtain ⟨X, rX, mX⟩ := hBox (Ks.filter (· = "atom")) (fun d m => (List.mem_filter.mp m).1)
        (fun h => absurd h full) (fun _ => rfl)
      have hD' : ∀ d ∈ Ks.filter (· ≠ "atom"), d ∈ domainKinds := fun d m => subKs d (List.mem_filter.mp m).1
      have hA' : "atom" ∉ Ks.filter (· ≠ "atom") := fun m => by simpa using (List.mem_filter.mp m).2
      simp [hL', part, rX]
      by_cases wn : Ks.filter (· ≠ "atom") = []
      · have wn' : List.filter (fun x => !decide (x = "atom")) Ks = [] := by simpa using wn
        simp [wn', Term.list]
        have MZ := mX
        have semZ : ∀ w, BoxSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) (.map []) Bool.true
            "force" (Ks.filter (· = "atom")) w ↔ UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) []
            (.map N) Ks "force" w := fun w => by
          have := semAll (Ks.filter (· = "atom")) (Ks.filter (· ≠ "atom")) _ (fun _ => False) (fun w => Iff.rfl)
            (fun w => ⟨False.elim, fun h => absurd wn h.1⟩) (Or.inr ⟨full, rfl, rfl⟩) w
          simpa using this
        rcases mapsD_casesL MZ with ⟨rfl, emp⟩ | ⟨c, neZ, lc, fc, sc⟩
        · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_neg_delBW (st := st) ob mz obT mono sub fT fN ops inB cv hn (Or.inl rfl) lines hl
            ks [] (by simp) Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs)
          obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (S := UpdSemD den
            (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks "force") fun w => by
              rw [sB', ← semZ]; simp only [List.not_mem_nil, false_and, exists_false, false_iff]; exact emp w
          simp only [Term.list] at rN1
          rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
          · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inl ⟨rfl, emp'⟩⟩
            simp [boolAtom] at rN1 rN2 ⊢; simp [rN1, rN2, rr]
          · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inr ⟨r, rfl, fr, sr⟩⟩
            simp [boolAtom] at rN1 rN2 ⊢; simp [rN1, rN2, rr]
        · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_neg_delBW (st := st) ob mz obT mono sub fT fN ops inB cv hn (Or.inl rfl) lines hl
            ks [c] (by simpa using mfield_lvl mono (by unfold updMapsLvlBW; omega) fc) Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs)
          obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (S := UpdSemD den
            (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks "force") fun w => by
              rw [sB', ← semZ]; simp only [List.mem_singleton, exists_eq_left]; exact sc w
          rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
          · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inl ⟨rfl, emp'⟩⟩
            simp [boolAtom] at rN1 rN2 ⊢; simp [neZ, getMapKeys_single, lc, Option.toList]
            simp [Term.list] at rN1; simp [rN1, rN2, rr]
          · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inr ⟨r, rfl, fr, sr⟩⟩
            simp [boolAtom] at rN1 rN2 ⊢; simp [neZ, getMapKeys_single, lc, Option.toList]
            simp [Term.list] at rN1; simp [rN1, rN2, rr]


      · obtain ⟨R, rW, mR⟩ := widen_partBW ob obT mono sub fT fN ops inB subcB lines (by unfold updLvlBW updMapsLvlBW at hM; omega) (n := n + 1) (by omega) ob.none Bool.true (Or.inl rfl) (Or.inl rfl)
          (Ks.filter (· ≠ "atom")) hA' hD' wn hl'
        obtain ⟨Z, rZ, MZ⟩ := mapsD_unionL obT mono sub fT fN ops (j := boxGLvlBW lines + wlev lines) (by unfold updLvlBW updMapsLvlBW at hM; omega) (m := n + 5) (by omega)
            (MapsDL.mono (fun h => lvl_le mono (by omega) h) mX) (MapsDL.mono (fun h => lvl_le mono (by omega) h) mR)
        have wsCmp : ¬(Term.list ((Ks.filter (· ≠ "atom")).map Term.atom) = .nil) := by
          cases h : Ks.filter (· ≠ "atom") with
          | nil => exact absurd h wn
          | cons d ds => simp [Term.list]
        simp at wsCmp rW
        simp [wsCmp, rW, rZ]
        have semZ : ∀ w, (BoxSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) (.map []) Bool.true
            "force" (Ks.filter (· = "atom")) w ∨ WRes den (fun u => ∃ L ∈ lines, InMLine den L u) (.map [])
            "force" (Ks.filter (· ≠ "atom")) w) ↔ UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) []
            (.map N) Ks "force" w := fun w =>
          semAll (Ks.filter (· = "atom")) (Ks.filter (· ≠ "atom")) _ _ (fun w => Iff.rfl)
            (fun w => ⟨fun h => ⟨wn, h⟩, fun h => h.2⟩) (Or.inr ⟨full, rfl, rfl⟩) w
        rcases mapsD_casesL MZ with ⟨rfl, emp⟩ | ⟨c, neZ, lc, fc, sc⟩
        · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_neg_delBW (st := st) ob mz obT mono sub fT fN ops inB cv hn (Or.inl rfl) lines hl
            ks [] (by simp) Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs)
          obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (S := UpdSemD den
            (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks "force") fun w => by
              rw [sB', ← semZ]; simp only [List.not_mem_nil, false_and, exists_false, false_iff]; exact emp w
          simp only [Term.list] at rN1
          rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
          · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inl ⟨rfl, emp'⟩⟩
            simp [boolAtom] at rN1 rN2 ⊢; simp [rN1, rN2, rr]
          · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inr ⟨r, rfl, fr, sr⟩⟩
            simp [boolAtom] at rN1 rN2 ⊢; simp [rN1, rN2, rr]
        · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_neg_delBW (st := st) ob mz obT mono sub fT fN ops inB cv hn (Or.inl rfl) lines hl
            ks [c] (by simpa using mfield_lvl mono (by unfold updMapsLvlBW; omega) fc) Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs)
          obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (S := UpdSemD den
            (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks "force") fun w => by
              rw [sB', ← semZ]; simp only [List.mem_singleton, exists_eq_left]; exact sc w
          rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
          · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inl ⟨rfl, emp'⟩⟩
            simp [boolAtom] at rN1 rN2 ⊢; simp [neZ, getMapKeys_single, lc, Option.toList]
            simp [Term.list] at rN1; simp [rN1, rN2, rr]
          · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inr ⟨r, rfl, fr, sr⟩⟩
            simp [boolAtom] at rN1 rN2 ⊢; simp [neZ, getMapKeys_single, lc, Option.toList]
            simp [Term.list] at rN1; simp [rN1, rN2, rr]
  · simp [splitT, hR, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, Erlang.erlang.«not/1», m₃,
      r₁', r₂', rE', Erlang.erlang.«--/2», Term.properList?, mk0, Erlang.sets.«to_list/1»,
      Erlang.maps.«keys/1», keysN, append_list, rR']
    have hks' : ∀ s ∈ ks, s ∉ setStrs N := fun s m h => setStrs_mem.mp h (hks s m)
    have lnKS' : ∀ L ∈ lines, ∀ s, LineNames L s → s ∈ setStrs N ∨ s ∈ ks := fun L mL s h =>
      (lnKS L mL s h).imp setStrs_mem.mpr id
    have hl' : ∀ L ∈ lines, MLine B L := fun L mL => (hl L mL).1
    obtain ⟨Ks, rKs, mKs, ndKs, subKs, -⟩ := kinds_usort (Ds.map Term.atom) fun d md => by
      obtain ⟨s, ms, rfl⟩ := List.mem_map.mp md; exact ⟨s, hDs s ms, rfl⟩
    have memK0 : ∀ d, d ∈ Ks ↔ d ∈ Ds := fun d => by rw [mKs]; simp
    have memKs : ∀ d, d ∈ Ks ↔ d ∈ Ds ∧ ("keep" ≠ "reject" ∨
        KindHeld (fun u => ∃ L ∈ lines, InMLine den L u) d) := fun d => by simpa using memK0 d
    have aK : "atom" ∈ Ks := (memK0 _).mpr hat
    have full : ¬("keep" ≠ "keep" ∧ FullK Ks) := fun h => h.1 rfl
    have semAll : ∀ (Bx Ws : List String) (SB SW : MW V → Prop),
        (∀ w, SB w ↔ BoxSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) (.map []) Bool.true "keep"
          Bx w) →
        (∀ w, SW w ↔ Ws ≠ [] ∧ WRes den (fun u => ∃ L ∈ lines, InMLine den L u) (.map []) "keep" Ws w) →
        Bx = Ks.filter (· = "atom") → Ws = Ks.filter (· ≠ "atom") →
        ∀ w, (SB w ∨ SW w) ↔ UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks "keep" w := by
      intro Bx Ws SB SW hB hW eB eW w
      subst eB eW
      rw [hB, hW]
      simp [UpdSemD]
    have dne' : Term.list (Ds.map Term.atom) ≠ .nil := by
      cases Ds with
      | nil => simp at hat
      | cons _ _ => simp [Term.list]
    have part := partition_atom (n + 5) Ks
    obtain ⟨X, rX, mX⟩ : ∃ X, Elixir.Module.Types.Descr.«map_update_box/6» (D (n + 6)) bdd (Term.list lines)
        (Term.list (ks.map Term.atom)) (Term.list ((Ks.filter (· = "atom")).map Term.atom)) (cOp (.map []) Bool.true "keep")
        (Term.list (AK.map Term.atom)) = .ok (.map X) ∧
        MapsDL (F (boxGLvlBW lines)) Ty den X (BoxSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) (.map []) Bool.true
          "keep" (Ks.filter (· = "atom"))) := by
      have hlen : (Ks.filter (· = "atom")).length = 12 ↔ ∀ d ∈ domainKinds, d ∈ Ks.filter (· = "atom") := by
        constructor
        · intro h
          have : (Ks.filter (· = "atom")).length ≤ 1 := by
            have nd := ndKs.filter (fun x => decide (x = "atom"))
            have all : ∀ x ∈ Ks.filter (· = "atom"), x = "atom" := fun x m => by
              simpa using (List.mem_filter.mp m).2
            generalize Ks.filter (· = "atom") = l at nd all
            match l, nd, all with
            | [], _, _ => simp
            | [_], _, _ => simp
            | x :: y :: t, nd, all =>
              exfalso
              have ex := all x List.mem_cons_self
              have ey := all y (List.mem_cons_of_mem _ List.mem_cons_self)
              exact (List.nodup_cons.mp nd).1 (by rw [ex, ← ey]; exact List.mem_cons_self)
          omega
        · intro h
          have := h "binary" (by simp [domainKinds])
          simp at this
      obtain ⟨X, rX, mX⟩ := box_partBW ob mz obT mono sub fT fN ops inB cv subcB lines (by unfold updLvlBW updMapsLvlBW at hM; omega) (n := n + 2) (by omega) bdd hl hne fbd sbd ob.none (Or.inr ⟨[], rfl⟩) Bool.true
        (Or.inr (Or.inl rfl)) (setStrs N) ks AK hks' (fun s => hAK s) lnKS' (Ks.filter (· = "atom"))
        (fun d m => subKs d (List.mem_filter.mp m).1) (Or.inl (by simp [aK])) hlen
      refine ⟨X, ?_, mX⟩
      exact rX
    have hD' : ∀ d ∈ Ks.filter (· ≠ "atom"), d ∈ domainKinds := fun d m => subKs d (List.mem_filter.mp m).1
    have hA' : "atom" ∉ Ks.filter (· ≠ "atom") := fun m => by simpa using (List.mem_filter.mp m).2
    have o1 : Lynx.Except.orElse (Except.ok (boolAtom f₁)) (Except.ok (.atom "true")) Bool.true = .ok (.atom "true") := by
      cases f₁ <;> rfl
    have o2 : Lynx.Except.orElse (Except.ok (boolAtom f₁)) (Except.ok (.atom "false")) Bool.true = .ok (boolAtom f₁) := by
      cases f₁ <;> rfl
    simp [dne', rKs, Erlang.erlang.«element/2», part, rX, o1, o2]
    by_cases wn : Ks.filter (· ≠ "atom") = []
    · have wn' : List.filter (fun x => !decide (x = "atom")) Ks = [] := by simpa using wn
      simp [wn', Term.list]
      have MZ := mX
      have semZ : ∀ w, BoxSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) (.map []) Bool.true
          "keep" (Ks.filter (· = "atom")) w ↔ UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) []
          (.map N) Ks "keep" w := fun w => by
        have := semAll (Ks.filter (· = "atom")) (Ks.filter (· ≠ "atom")) _ (fun _ => False) (fun w => Iff.rfl)
          (fun w => ⟨False.elim, fun h => absurd wn h.1⟩) rfl rfl w
        simpa using this
      rcases mapsD_casesL MZ with ⟨rfl, emp⟩ | ⟨c, neZ, lc, fc, sc⟩
      · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_neg_delBW (st := st) ob mz obT mono sub fT fN ops inB cv hn (Or.inr (Or.inl rfl)) lines hl
          ks [] (by simp) f₁ hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs)
        obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (S := UpdSemD den
          (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks "keep") fun w => by
            rw [sB', ← semZ]; simp only [List.not_mem_nil, false_and, exists_false, false_iff]; exact emp w
        simp only [Term.list] at rN1
        rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
        · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inl ⟨rfl, emp'⟩⟩
          cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [rN1, rN2, rr]
        · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inr ⟨r, rfl, fr, sr⟩⟩
          cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [rN1, rN2, rr]
      · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_neg_delBW (st := st) ob mz obT mono sub fT fN ops inB cv hn (Or.inr (Or.inl rfl)) lines hl
          ks [c] (by simpa using mfield_lvl mono (by unfold updMapsLvlBW; omega) fc) f₁ hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs)
        obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (S := UpdSemD den
          (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks "keep") fun w => by
            rw [sB', ← semZ]; simp only [List.mem_singleton, exists_eq_left]; exact sc w
        rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
        · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inl ⟨rfl, emp'⟩⟩
          cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [neZ, getMapKeys_single, lc, Option.toList] <;>
            simp [Term.list] at rN1 <;> simp [rN1, rN2, rr]
        · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inr ⟨r, rfl, fr, sr⟩⟩
          cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [neZ, getMapKeys_single, lc, Option.toList] <;>
            simp [Term.list] at rN1 <;> simp [rN1, rN2, rr]


    · obtain ⟨R, rW, mR⟩ := widen_partBW ob obT mono sub fT fN ops inB subcB lines (by unfold updLvlBW updMapsLvlBW at hM; omega) (n := n + 1) (by omega) ob.none Bool.true (Or.inl rfl) (Or.inr (Or.inl rfl))
        (Ks.filter (· ≠ "atom")) hA' hD' wn hl'
      obtain ⟨Z, rZ, MZ⟩ := mapsD_unionL obT mono sub fT fN ops (j := boxGLvlBW lines + wlev lines) (by unfold updLvlBW updMapsLvlBW at hM; omega) (m := n + 5) (by omega)
            (MapsDL.mono (fun h => lvl_le mono (by omega) h) mX) (MapsDL.mono (fun h => lvl_le mono (by omega) h) mR)
      have wsCmp : ¬(Term.list ((Ks.filter (· ≠ "atom")).map Term.atom) = .nil) := by
        cases h : Ks.filter (· ≠ "atom") with
        | nil => exact absurd h wn
        | cons d ds => simp [Term.list]
      simp at wsCmp rW
      simp [wsCmp, rW, rZ]
      have semZ : ∀ w, (BoxSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) (.map []) Bool.true
          "keep" (Ks.filter (· = "atom")) w ∨ WRes den (fun u => ∃ L ∈ lines, InMLine den L u) (.map [])
          "keep" (Ks.filter (· ≠ "atom")) w) ↔ UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) []
          (.map N) Ks "keep" w := fun w =>
        semAll (Ks.filter (· = "atom")) (Ks.filter (· ≠ "atom")) _ _ (fun w => Iff.rfl)
          (fun w => ⟨fun h => ⟨wn, h⟩, fun h => h.2⟩) rfl rfl w
      rcases mapsD_casesL MZ with ⟨rfl, emp⟩ | ⟨c, neZ, lc, fc, sc⟩
      · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_neg_delBW (st := st) ob mz obT mono sub fT fN ops inB cv hn (Or.inr (Or.inl rfl)) lines hl
          ks [] (by simp) f₁ hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs)
        obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (S := UpdSemD den
          (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks "keep") fun w => by
            rw [sB', ← semZ]; simp only [List.not_mem_nil, false_and, exists_false, false_iff]; exact emp w
        simp only [Term.list] at rN1
        rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
        · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inl ⟨rfl, emp'⟩⟩
          cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [rN1, rN2, rr]
        · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inr ⟨r, rfl, fr, sr⟩⟩
          cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [rN1, rN2, rr]
      · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_neg_delBW (st := st) ob mz obT mono sub fT fN ops inB cv hn (Or.inr (Or.inl rfl)) lines hl
          ks [c] (by simpa using mfield_lvl mono (by unfold updMapsLvlBW; omega) fc) f₁ hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs)
        obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (S := UpdSemD den
          (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks "keep") fun w => by
            rw [sB', ← semZ]; simp only [List.mem_singleton, exists_eq_left]; exact sc w
        rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
        · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inl ⟨rfl, emp'⟩⟩
          cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [neZ, getMapKeys_single, lc, Option.toList] <;>
            simp [Term.list] at rN1 <;> simp [rN1, rN2, rr]
        · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inr ⟨r, rfl, fr, sr⟩⟩
          cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [neZ, getMapKeys_single, lc, Option.toList] <;>
            simp [Term.list] at rN1 <;> simp [rN1, rN2, rr]
  · simp [splitT, hR, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, Erlang.erlang.«not/1», mv,
      r₁', r₂', rE', Erlang.erlang.«--/2», Term.properList?, mk0, Erlang.sets.«to_list/1»,
      Erlang.maps.«keys/1», keysN, append_list, rR']
    have hks' : ∀ s ∈ ks, s ∉ setStrs N := fun s m h => setStrs_mem.mp h (hks s m)
    have lnKS' : ∀ L ∈ lines, ∀ s, LineNames L s → s ∈ setStrs N ∨ s ∈ ks := fun L mL s h =>
      (lnKS L mL s h).imp setStrs_mem.mpr id
    have hl' : ∀ L ∈ lines, MLine B L := fun L mL => (hl L mL).1
    obtain ⟨-, NK, -, -, -, -, -, lnNK, -⟩ := box_named (E := B) (n + 1) lines hl' AK
    have hA1 : ∀ d ∈ val₁, ∃ s ∈ domainKinds, d = .atom s := fun d md => by
      obtain ⟨s, ms, rfl, -⟩ := (vD₁ d).mp md; exact ⟨s, hDs s ms, rfl⟩
    obtain ⟨Ks, rKs, mKs, ndKs, subKs, lenKs⟩ := kinds_usort val₁ hA1
    have memKs : ∀ d, d ∈ Ks ↔ d ∈ Ds ∧ KindHeld (fun u => ∃ L ∈ lines, InMLine den L u) d := fun d => by
      rw [mKs, vD₁]
      constructor
      · rintro ⟨s, ms, e, h⟩
        cases e
        exact ⟨ms, (kind_heldBW ob hl hne lnNK (hDs d ms)).mpr h⟩
      · rintro ⟨ms, h⟩
        exact ⟨d, ms, rfl, (kind_heldBW ob hl hne lnNK (hDs d ms)).mp h⟩
    have noAtom : "atom" ∉ Ks → ∀ L ∈ lines, ∀ x, ¬LineTag den L "atom" x := fun na L mL x hx =>
      na ((memKs _).mpr ⟨hat, (kind_heldBW ob hl hne lnNK (hDs _ hat)).mpr ⟨L, mL, x, hx⟩⟩)
    by_cases v0 : val₁ = []
    · subst v0
      have Ks0 : Ks = [] := by
        cases Ks with
        | nil => rfl
        | cons k _ => exact absurd ((mKs k).mp List.mem_cons_self) (by simp)
      subst Ks0
      have part := partition_atom (n + 5) []
      simp only [List.map_nil, List.filter_nil] at part
      obtain ⟨X, rX, mX⟩ := box_partBW ob mz obT mono sub fT fN ops inB cv subcB lines (by unfold updLvlBW updMapsLvlBW at hM; omega) (n := n + 2) (by omega) bdd hl hne fbd sbd ob.none (Or.inr ⟨[], rfl⟩) Bool.true
        (Or.inr (Or.inr rfl)) (setStrs N) ks AK hks' (fun s => hAK s) lnKS' [] (by simp)
        (Or.inr ⟨rfl, noAtom (by simp)⟩)
        ⟨fun h => by simp at h, fun h => by simpa using h "atom" (by simp [domainKinds])⟩
      replace rX : Elixir.Module.Types.Descr.«map_update_box/6» (D (n + 6)) bdd (Term.list lines)
          (Term.list (ks.map Term.atom)) .nil (cOp (.map []) Bool.true "reject") (Term.list (AK.map Term.atom)) = .ok (.map X) := by
        exact rX
      simp [Term.list, boolAtom, Lynx.Except.orElse,
        Erlang.erlang.«element/2», Erlang.erlang.«length/1», Lynx.Term.compare_integers, part, rX]
      have semB : ∀ w, BoxSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) (.map []) Bool.true "reject"
          [] w ↔ UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) [] "reject" w := by
        intro w
        have nf : ¬FullK ([] : List String) := fun h => by simpa using h "atom" (by simp [domainKinds])
        simp [UpdSemD, nf]
      rcases mapsD_casesL mX with ⟨rfl, emp⟩ | ⟨c, neX, lc, fc, sc⟩
      · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_neg_delBW (st := st) ob mz obT mono sub fT fN ops inB cv hn (Or.inr (Or.inr rfl)) lines hl
          ks [] (by simp) f₁ hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs)
        obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (S := UpdSemD den
          (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) [] "reject") fun w => by
            rw [sB', ← semB]; simp only [List.not_mem_nil, false_and, exists_false, false_iff]; exact emp w
        simp only [Term.list] at rN1
        rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
        · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, [], fun d => by simpa using memKs d, Or.inl ⟨rfl, emp'⟩⟩
          cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [rN1, rN2, rr]
        · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, [], fun d => by simpa using memKs d,
            Or.inr ⟨r, rfl, fr, sr⟩⟩
          cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [rN1, rN2, rr]
      · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_neg_delBW (st := st) ob mz obT mono sub fT fN ops inB cv hn (Or.inr (Or.inr rfl)) lines hl
          ks [c] (by simpa using mfield_lvl mono (by unfold updMapsLvlBW; omega) fc) f₁ hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs)
        obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (S := UpdSemD den
          (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) [] "reject") fun w => by
            rw [sB', ← semB]; simp only [List.mem_singleton, exists_eq_left]; exact sc w
        have mapE : Term.map X ≠ Term.map [] := fun e => neX (by injection e)
        rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
        · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, [], fun d => by simpa using memKs d, Or.inl ⟨rfl, emp'⟩⟩
          cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [neX, getMapKeys_single, lc, Option.toList] <;>
            simp [Term.list] at rN1 <;> simp [rN1, rN2, rr]
        · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, [], fun d => by simpa using memKs d,
            Or.inr ⟨r, rfl, fr, sr⟩⟩
          cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [neX, getMapKeys_single, lc, Option.toList] <;>
            simp [Term.list] at rN1 <;> simp [rN1, rN2, rr]
    · have f1 : f₁ = Bool.true := vf₁ v0
      subst f1
      have vne' : Term.list val₁ ≠ .nil := by
        cases val₁ with
        | nil => exact absurd rfl v0
        | cons _ _ => simp [Term.list]
      have lenK : Erlang.erlang.«length/1» (Term.list (Ks.map Term.atom)) = .ok (.integer (Ks.length : Int)) := by
        simpa using length_list (Ks.map Term.atom)
      have fullI : Ks.length = 12 ↔ FullK Ks := by
        rw [lenKs]
        exact ⟨fun h d md => (mKs d).mpr (h d md), fun h d md => (mKs d).mp (h d md)⟩
      have semAll : ∀ (Bx Ws : List String) (SB SW : MW V → Prop),
          (∀ w, SB w ↔ BoxSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) (.map []) Bool.true "reject"
            Bx w) →
          (∀ w, SW w ↔ Ws ≠ [] ∧ WRes den (fun u => ∃ L ∈ lines, InMLine den L u) (.map []) "reject" Ws w) →
          ((FullK Ks ∧ Bx = Ks ∧ Ws = []) ∨ (¬FullK Ks ∧ Bx = Ks.filter (· = "atom") ∧ Ws = Ks.filter (· ≠ "atom"))) →
          ∀ w, (SB w ∨ SW w) ↔ UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks "reject" w := by
        intro Bx Ws SB SW hB hW hc w
        rw [hB, hW]
        rcases hc with ⟨hf, rfl, rfl⟩ | ⟨hf, rfl, rfl⟩
        · simp [UpdSemD, hf]
        · simp [UpdSemD, hf]
      -- The descr: the box, and the widened kinds.
      have hBox : ∀ Bx : List String, (∀ d ∈ Bx, d ∈ Ks) → (FullK Ks → Bx = Ks) →
          (¬FullK Ks → Bx = Ks.filter (· = "atom")) →
          ∃ X, Elixir.Module.Types.Descr.«map_update_box/6» (D (n + 6)) bdd (Term.list lines)
            (Term.list (ks.map Term.atom)) (Term.list (Bx.map Term.atom)) (cOp (.map []) Bool.true "reject")
            (Term.list (AK.map Term.atom)) = .ok (.map X) ∧
          MapsDL (F (boxGLvlBW lines)) Ty den X (BoxSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) (.map []) Bool.true
            "reject" Bx) := by
        intro Bx subX hf hnf
        have hAt : "atom" ∈ Bx ∨ ("reject" = "reject" ∧ ∀ L ∈ lines, ∀ x, ¬LineTag den L "atom" x) := by
          by_cases ak : "atom" ∈ Ks
          · left
            by_cases full : FullK Ks
            · rw [hf full]; exact ak
            · rw [hnf full]; simp [ak]
          · exact Or.inr ⟨rfl, noAtom ak⟩
        have hlen : Bx.length = 12 ↔ ∀ d ∈ domainKinds, d ∈ Bx := by
          by_cases full : FullK Ks
          · rw [hf full, fullI]; exact Iff.rfl
          · rw [hnf full]
            constructor
            · intro h
              have : (Ks.filter (· = "atom")).length ≤ 1 := by
                have nd := ndKs.filter (fun x => decide (x = "atom"))
                have all : ∀ x ∈ Ks.filter (· = "atom"), x = "atom" := fun x m => by
                  simpa using (List.mem_filter.mp m).2
                generalize Ks.filter (· = "atom") = l at nd all
                match l, nd, all with
                | [], _, _ => simp
                | [_], _, _ => simp
                | x :: y :: t, nd, all =>
                  exfalso
                  have ex := all x List.mem_cons_self
                  have ey := all y (List.mem_cons_of_mem _ List.mem_cons_self)
                  exact (List.nodup_cons.mp nd).1 (by rw [ex, ← ey]; exact List.mem_cons_self)
              omega
            · intro h
              have := h "binary" (by simp [domainKinds])
              simp at this
        obtain ⟨X, rX, mX⟩ := box_partBW ob mz obT mono sub fT fN ops inB cv subcB lines (by unfold updLvlBW updMapsLvlBW at hM; omega) (n := n + 2) (by omega) bdd hl hne fbd sbd ob.none (Or.inr ⟨[], rfl⟩) Bool.true
          (Or.inr (Or.inr rfl)) (setStrs N) ks AK hks' (fun s => hAK s) lnKS' Bx
          (fun d md => subKs d (subX d md)) hAt hlen
        refine ⟨X, ?_, mX⟩
        exact rX
      simp [vne', boolAtom, Lynx.Except.orElse, rKs, Erlang.erlang.«element/2», lenK,
        Lynx.Term.compare_integers]
      by_cases full : FullK Ks
      · have hL' : ((Ks.length : Int) = 12) := by have := fullI.mpr full; omega
        obtain ⟨Z, rZ, MZ⟩ := hBox Ks (fun d m => m) (fun _ => rfl) (fun h => absurd full h)
        have semZ : ∀ w, BoxSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) (.map []) Bool.true
            "reject" Ks w ↔ UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks "reject" w := fun w => by
          have := semAll Ks [] _ (fun _ => False) (fun w => Iff.rfl) (fun w => by simp) (Or.inl ⟨full, rfl, rfl⟩) w
          simpa using this
        simp [hL', rZ, Term.list]
        rcases mapsD_casesL MZ with ⟨rfl, emp⟩ | ⟨c, neZ, lc, fc, sc⟩
        · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_neg_delBW (st := st) ob mz obT mono sub fT fN ops inB cv hn (Or.inr (Or.inr rfl)) lines hl
            ks [] (by simp) Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs)
          obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (S := UpdSemD den
            (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks "reject") fun w => by
              rw [sB', ← semZ]; simp only [List.not_mem_nil, false_and, exists_false, false_iff]; exact emp w
          simp only [Term.list] at rN1
          rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
          · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inl ⟨rfl, emp'⟩⟩
            simp [boolAtom] at rN1 rN2 ⊢; simp [rN1, rN2, rr]
          · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inr ⟨r, rfl, fr, sr⟩⟩
            simp [boolAtom] at rN1 rN2 ⊢; simp [rN1, rN2, rr]
        · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_neg_delBW (st := st) ob mz obT mono sub fT fN ops inB cv hn (Or.inr (Or.inr rfl)) lines hl
            ks [c] (by simpa using mfield_lvl mono (by unfold updMapsLvlBW; omega) fc) Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs)
          obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (S := UpdSemD den
            (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks "reject") fun w => by
              rw [sB', ← semZ]; simp only [List.mem_singleton, exists_eq_left]; exact sc w
          rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
          · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inl ⟨rfl, emp'⟩⟩
            simp [boolAtom] at rN1 rN2 ⊢; simp [neZ, getMapKeys_single, lc, Option.toList]
            simp [Term.list] at rN1; simp [rN1, rN2, rr]
          · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inr ⟨r, rfl, fr, sr⟩⟩
            simp [boolAtom] at rN1 rN2 ⊢; simp [neZ, getMapKeys_single, lc, Option.toList]
            simp [Term.list] at rN1; simp [rN1, rN2, rr]

      · have hL' : ¬((Ks.length : Int) = 12) := by intro h; exact full (fullI.mp (by omega))
        have part := partition_atom (n + 5) Ks
        obtain ⟨X, rX, mX⟩ := hBox (Ks.filter (· = "atom")) (fun d m => (List.mem_filter.mp m).1)
          (fun h => absurd h full) (fun _ => rfl)
        have hD' : ∀ d ∈ Ks.filter (· ≠ "atom"), d ∈ domainKinds := fun d m => subKs d (List.mem_filter.mp m).1
        have hA' : "atom" ∉ Ks.filter (· ≠ "atom") := fun m => by simpa using (List.mem_filter.mp m).2
        simp [hL', part, rX]
        by_cases wn : Ks.filter (· ≠ "atom") = []
        · have wn' : List.filter (fun x => !decide (x = "atom")) Ks = [] := by simpa using wn
          simp [wn', Term.list]
          have MZ := mX
          have semZ : ∀ w, BoxSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) (.map []) Bool.true
              "reject" (Ks.filter (· = "atom")) w ↔ UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) []
              (.map N) Ks "reject" w := fun w => by
            have := semAll (Ks.filter (· = "atom")) (Ks.filter (· ≠ "atom")) _ (fun _ => False) (fun w => Iff.rfl)
              (fun w => ⟨False.elim, fun h => absurd wn h.1⟩) (Or.inr ⟨full, rfl, rfl⟩) w
            simpa using this
          rcases mapsD_casesL MZ with ⟨rfl, emp⟩ | ⟨c, neZ, lc, fc, sc⟩
          · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_neg_delBW (st := st) ob mz obT mono sub fT fN ops inB cv hn (Or.inr (Or.inr rfl)) lines hl
              ks [] (by simp) Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs)
            obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (S := UpdSemD den
              (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks "reject") fun w => by
                rw [sB', ← semZ]; simp only [List.not_mem_nil, false_and, exists_false, false_iff]; exact emp w
            simp only [Term.list] at rN1
            rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
            · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inl ⟨rfl, emp'⟩⟩
              simp [boolAtom] at rN1 rN2 ⊢; simp [rN1, rN2, rr]
            · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inr ⟨r, rfl, fr, sr⟩⟩
              simp [boolAtom] at rN1 rN2 ⊢; simp [rN1, rN2, rr]
          · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_neg_delBW (st := st) ob mz obT mono sub fT fN ops inB cv hn (Or.inr (Or.inr rfl)) lines hl
              ks [c] (by simpa using mfield_lvl mono (by unfold updMapsLvlBW; omega) fc) Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs)
            obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (S := UpdSemD den
              (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks "reject") fun w => by
                rw [sB', ← semZ]; simp only [List.mem_singleton, exists_eq_left]; exact sc w
            rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
            · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inl ⟨rfl, emp'⟩⟩
              simp [boolAtom] at rN1 rN2 ⊢; simp [neZ, getMapKeys_single, lc, Option.toList]
              simp [Term.list] at rN1; simp [rN1, rN2, rr]
            · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inr ⟨r, rfl, fr, sr⟩⟩
              simp [boolAtom] at rN1 rN2 ⊢; simp [neZ, getMapKeys_single, lc, Option.toList]
              simp [Term.list] at rN1; simp [rN1, rN2, rr]


        · obtain ⟨R, rW, mR⟩ := widen_partBW ob obT mono sub fT fN ops inB subcB lines (by unfold updLvlBW updMapsLvlBW at hM; omega) (n := n + 1) (by omega) ob.none Bool.true (Or.inl rfl) (Or.inr (Or.inr rfl))
            (Ks.filter (· ≠ "atom")) hA' hD' wn hl'
          obtain ⟨Z, rZ, MZ⟩ := mapsD_unionL obT mono sub fT fN ops (j := boxGLvlBW lines + wlev lines) (by unfold updLvlBW updMapsLvlBW at hM; omega) (m := n + 5) (by omega)
            (MapsDL.mono (fun h => lvl_le mono (by omega) h) mX) (MapsDL.mono (fun h => lvl_le mono (by omega) h) mR)
          have wsCmp : ¬(Term.list ((Ks.filter (· ≠ "atom")).map Term.atom) = .nil) := by
            cases h : Ks.filter (· ≠ "atom") with
            | nil => exact absurd h wn
            | cons d ds => simp [Term.list]
          simp at wsCmp rW
          simp [wsCmp, rW, rZ]
          have semZ : ∀ w, (BoxSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) (.map []) Bool.true
              "reject" (Ks.filter (· = "atom")) w ∨ WRes den (fun u => ∃ L ∈ lines, InMLine den L u) (.map [])
              "reject" (Ks.filter (· ≠ "atom")) w) ↔ UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) []
              (.map N) Ks "reject" w := fun w =>
            semAll (Ks.filter (· = "atom")) (Ks.filter (· ≠ "atom")) _ _ (fun w => Iff.rfl)
              (fun w => ⟨fun h => ⟨wn, h⟩, fun h => h.2⟩) (Or.inr ⟨full, rfl, rfl⟩) w
          rcases mapsD_casesL MZ with ⟨rfl, emp⟩ | ⟨c, neZ, lc, fc, sc⟩
          · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_neg_delBW (st := st) ob mz obT mono sub fT fN ops inB cv hn (Or.inr (Or.inr rfl)) lines hl
              ks [] (by simp) Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs)
            obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (S := UpdSemD den
              (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks "reject") fun w => by
                rw [sB', ← semZ]; simp only [List.not_mem_nil, false_and, exists_false, false_iff]; exact emp w
            simp only [Term.list] at rN1
            rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
            · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inl ⟨rfl, emp'⟩⟩
              simp [boolAtom] at rN1 rN2 ⊢; simp [rN1, rN2, rr]
            · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inr ⟨r, rfl, fr, sr⟩⟩
              simp [boolAtom] at rN1 rN2 ⊢; simp [rN1, rN2, rr]
          · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_neg_delBW (st := st) ob mz obT mono sub fT fN ops inB cv hn (Or.inr (Or.inr rfl)) lines hl
              ks [c] (by simpa using mfield_lvl mono (by unfold updMapsLvlBW; omega) fc) Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs)
            obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (S := UpdSemD den
              (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks "reject") fun w => by
                rw [sB', ← semZ]; simp only [List.mem_singleton, exists_eq_left]; exact sc w
            rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
            · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inl ⟨rfl, emp'⟩⟩
              simp [boolAtom] at rN1 rN2 ⊢; simp [neZ, getMapKeys_single, lc, Option.toList]
              simp [Term.list] at rN1; simp [rN1, rN2, rr]
            · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inr ⟨r, rfl, fr, sr⟩⟩
              simp [boolAtom] at rN1 rN2 ⊢; simp [neZ, getMapKeys_single, lc, Option.toList]
              simp [Term.list] at rN1; simp [rN1, rN2, rr]

theorem upd_dnf_delBW {n : Nat} (hn : K + 4 ≤ n) {md : String} (hmd : Mode md) (st : Bool) (bdd : Term)
    (fbd : MField B bdd)
    (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hne : lines ≠ [])
    (sbd : ∀ w, denMF Ty den bdd w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w) {rk Ds : List String} {neg : Term}
    (ok : SplitOk (rk.map Term.atom) neg (Ds.map Term.atom)) (nr : ∀ N, neg = .map N → rk = [])
    (hneg : ∀ N, neg = .map N → (∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) ∧ ∃ ks : List String,
      Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) (.map N) bdd =
        .ok (Term.list (ks.map Term.atom)) ∧ (∀ s ∈ ks, mapLookup N (.atom s) = none) ∧
      ∀ L ∈ lines, ∀ s, LineNames L s → mapLookup N (.atom s) ≠ none ∨ s ∈ ks)
    (hM : ∀ k : Nat, (neg = .atom "nil" → k = 0) → (∀ N, neg = .map N → ∀ R : List Term,
      Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) (.map N) bdd = .ok (Term.list R) →
        k = R.length) → updLvlBW lines rk.length Ds.length k ≤ M) :
    ∃ T Y er f, Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
        (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "true") (boolAtom st) =
        .ok (.tuple #[T, Y, er, f]) ∧
      ∃ Dm : List String, (∀ d, d ∈ Dm ↔ d ∈ Ds ∧ (md ≠ "reject" ∨
          KindHeld (fun u => ∃ L ∈ lines, InMLine den L u) d)) ∧
        MapsY Ty den Y (UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) rk neg Dm md) := by
  have hDs : ∀ s ∈ Ds, s ∈ domainKinds := fun s ms => by
    obtain ⟨s', ms', e⟩ := ok.hds _ (List.mem_map_of_mem ms); cases e; exact ms'
  rcases ok.hneg with rfl | ⟨N, rfl⟩
  · have hna : "atom" ∉ Ds := fun m => by
      obtain ⟨N, e⟩ := ok.hatom.mp (List.mem_map_of_mem m); cases e
    exact upd_dnf_nil_delBW ob mz obT mono sub fT fN ops inB cv subcB hn hmd st bdd lines hl hne rk Ds hDs hna
      (hM 0 (fun _ => rfl) (fun N e => by cases e))
  · obtain rfl := nr N rfl
    obtain ⟨hNa, ks, hR, hks, lnKS⟩ := hneg N rfl
    have hat : "atom" ∈ Ds := by
      have := ok.hatom.mpr ⟨N, rfl⟩
      obtain ⟨s, ms, e⟩ := List.mem_map.mp this; cases e; exact ms
    exact upd_dnf_neg_delBW ob mz obT mono sub fT fN ops inB cv subcB hn hmd st bdd fbd lines hl hne sbd N hNa ks
      hR hks lnKS Ds hDs hat (by
        have := hM ks.length (fun e => by cases e) (fun N' e R hR' => by
          cases e
          have := list_inj (Except.ok.inj (hR'.symm.trans hR))
          rw [this]; simp)
        simpa using this)


end

end Elixir.STTDescrProofsTest.Nest
