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

* `munion_list`/`munion_all`: `map_union_all/1` over the levels, with the semantics of the class `Ty` (the run of
  each optimized union is the same as an element of the next level and as an element of `Ty`).
* `mdnf_pop`, `put_linesL`, `put_static_dnfL`, `put_update_staticL`: leveled copies of the phase-1 put chain.
* `g_put_map`: `map_put_key/3` on a static map type of a group; the laws `g_put_badmap`, `g_put_subtype`. -/

/-! The put chain: lines of a map field over element types `B`, split at the key and united over the levels, with the
semantics of the class `Ty` above them. -/

section
variable {V : Type} {den : Term → V → Prop}

end

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4)) (obT : OptBase Ty V den K)
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inB : ∀ {a}, B a → F 0 a) (subB : ∀ {a}, B a → Ty a)
  (sub : ∀ {i a}, F i a → Ty a) (ops : ∀ S i, i < M → OptUAt (F i) (F i) (F (i + 1)) V den K S)
  (cv : ∀ {x}, MField B x → ∀ w, denMF B den x w = denMF Ty den x w)
include ob mz obT mono inB subB sub ops cv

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
  obtain ⟨r, rr, -, kr, sr⟩ := mdnf_pop ob mz obT mono inB subB sub ops cv hn a lines hl hc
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
  obtain ⟨r, rrU, fr, sr⟩ := munion_le1 (den := den) bdds lb fb
  have rr := rrU (n + 4)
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
  refine ⟨K, Kp, Kl, _, _, _, _, F, sp, sp', up, fun hx w => gdw_transferA sp.gc sp'.gc up hx w,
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
  obtain ⟨ob, -, -, -, -⟩ := fetch_base pl sp sp' up tr mapC inF sub (fun i hi => ops [] i hi) lift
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
      fun he v => lift_down lift he v) (tda_term n) cI cD).mono (by omega)
  have jsem : ElemDisjSem (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) GW (TDen Nd Ty) (· = []) :=
    ElemDisjSem.mono (ElemDisjSem.congrDen (ElemDisjSem.restrict pl.pk.ex.2.1 fun h => tda_mono (Nat.le_succ n) h)
      fun he v => lift_down lift he v) (by omega)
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
    g_update_map pl sp sp' up tr mapC mono inF sub ops lift obT hX sD a (leafPut_put obT a hv) hM hm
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
