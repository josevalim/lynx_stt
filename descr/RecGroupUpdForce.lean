module

public import Erlang.program
public import RecGroupPutFetch
public import RecGroupMapGetLaws

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update/5` forcing a static value at a single atom key of a static map type of a recursive group, returning the
old values: the put chain of `RecGroupMapPut` with the old field of `map_dnf_fetch_static/2` (`RecGroupMapFetch`),
united once more with the empty type. The law `map_update_force` for every group. -/

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4)) (obT : OptBase Ty V den K)
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inB : ∀ {a}, B a → F 0 a) (subB : ∀ {a}, B a → Ty a)
  (sub : ∀ {i a}, F i a → Ty a) (ops : ∀ S i, i < M → OptUAt (F i) (F i) (F (i + 1)) V den K S)
  (cv : ∀ {x}, MField B x → ∀ w, denMF B den x w = denMF Ty den x w)
  (resp : ∀ {i j e e' v}, F i e → F j e' → compare (fuel e e') e e' = .eq → den e' v → den e v)
include ob mz obT mono inB subB sub ops cv resp

/-- `map_update_static_dnf/6` forcing a constant at an atom key and returning the old values, on non-empty lines over
`B`: the values at the key of the maps of the lines, one level above the fetch, and the maps of the put. -/
theorem updf_force_static_dnf {n : Nat} (hn : K + 4 ≤ n) (a : String) {v : Term} (hv : Ty v)
    (bdd : Term) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hc : fcost lines + 1 ≤ M) :
    ∃ T Y, Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 4)) bdd (Term.list lines)
        (.tuple #[Term.list [.atom a], .nil, .atom "nil", .nil, .nil])
        (.tuple #[.tuple #[.atom "constant", .tuple #[v, .atom "false"]], .atom "force"]) (.atom "true")
        (.atom "true") = .ok (.tuple #[T, Y, .nil, .atom "true"]) ∧ F M T ∧
      (∀ x, den T x ↔ ∃ L ∈ lines, LongM den L a (some x)) ∧ PutMaps Ty den a (PutAt den v a) lines Y := by
  obtain ⟨Fo, rF, hF, sF⟩ := mdnf_fetchL ob mz mono inB (fun i hi => ops [] i hi) resp hn a lines hl (by omega)
  obtain ⟨bdds, rb, lb, fb, sb⟩ := put_linesL ob mz obT mono inB subB sub ops cv hn a (leafPut_putO obT a hv)
    lines hl (by omega)
  have rb : Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 3)) (Term.list lines) (.atom a)
      (.tuple #[.tuple #[.atom "constant", .tuple #[v, .atom "false"]], .atom "force"]) (.atom "true") (.atom "true") =
      .ok (.tuple #[Term.list bdds, Fo]) := by simpa [boolAtom] using rb Bool.true Fo (fun _ => rF)
  obtain ⟨ty, o, rfl, hty⟩ := hF
  obtain ⟨T, hT, rT, sT⟩ := (ops [] (fcost lines) (by omega)).opt_unionU hty
    (lvl_le mono (Nat.zero_le _) (inB ob.none))
  have rT := rT (n + 3) (by omega)
  have nk₁ : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 4))
      (.tuple #[.map [], .nil, .nil, .atom "false"])
      (Term.list lines) (.cons (.atom a) .nil)
      (.tuple #[.tuple #[.atom "constant", .tuple #[v, .atom "false"]], .atom "force"])
      (.atom "true") (.atom "true") (.atom "true") (.atom "true") =
      .ok (.tuple #[T, Term.list bdds, .nil, .atom "true"]) := by
    simp [Elixir.Module.Types.Descr.«map_update_named_keys/8», Erlang.erlang.«element/2», Erlang.erlang.«==/2»,
      Erlang.erlang.«not/1», Erlang.lists.«foldl/3», Erlang.lists.«foldl_1/3», Erlang.erlang.«is_function/2»,
      Erlang.program.«Elixir.Module.Types.Descr:-map_update_named_keys/8-fun-0-/2».pure,
      Elixir.Module.Types.Descr.«-map_update_named_keys/8-fun-0-/9», rb, Elixir.Module.Types.Descr.«opt_union/2», rT]
    rw [show (Term.nil) = Term.list [] from rfl, append_list]
    simp
  have nk₂ : ∀ acc, Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 4)) acc (Term.list lines) .nil
      (.tuple #[.tuple #[.atom "constant", .tuple #[v, .atom "false"]], .atom "force"])
      (.atom "false") (.atom "true") (.atom "true") (.atom "true") = .ok acc := fun acc => by
    simp [Elixir.Module.Types.Descr.«map_update_named_keys/8», Erlang.erlang.«element/2», Erlang.erlang.«==/2»,
      Erlang.erlang.«not/1», Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]
  unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
  simp [Elixir.Module.Types.Descr.«map_keys_from_negated_set/2», Erlang.erlang.«==/2», Erlang.erlang.«/=/2»,
    Lynx.Term.isMember, Erlang.erlang.«--/2», Erlang.erlang.«++/2», Erlang.erlang.«not/1», Term.list, Term.properList?,
    nk₁, nk₂, Elixir.Module.Types.Descr.«map_update_get_domains/5», Erlang.lists.«foldl/3»,
    Erlang.erlang.«is_function/2», Erlang.lists.«map/2»]
  have semT : ∀ x, den T x ↔ ∃ L ∈ lines, LongM den L a (some x) := by
    intro x
    rw [sT, ← sF, fieldSem_mk]
    have nx : ¬den (.map []) x := fun h => (none_fieldO (den := den) ob).2 (some x)
      (by rw [show (Term.atom "false") = boolAtom Bool.false from rfl, fieldSem_mk]; exact Or.inr ⟨x, rfl, h⟩)
    simp [nx]
  have hTM : F M T := lvl_le mono (by omega) hT
  obtain ⟨r, rr, fr, sr⟩ := munion_le1 (den := den) (m := n + 4) bdds lb fb
  have sem : ∀ w, denMF Ty den r w = Bool.true ↔ PutAt den v a w ∧ ∃ L ∈ lines, ∃ o, InMLine den L (setK a o w) :=
    fun w => (sr w).trans (sb w)
  by_cases bot : r = .atom "bdd_bot"
  · subst bot
    exact ⟨T, .map [], by simp [rr], hTM, semT, .atom "bdd_bot", fr, Or.inr ⟨rfl, fun w => denMF_bot w⟩, sem⟩
  · refine ⟨T, .map [(.atom "map", r)], ?_, hTM, semT, r, fr, Or.inl rfl, sem⟩
    simp only [rr, Lynx.Except.ok_bind]

/-- `map_update_static/5` forcing a constant at an atom key into a map field over `B` and returning the old values:
`:badmap` when the field is empty, otherwise the values at the key of its maps and the maps of the put. -/
theorem updf_force_update_static (esem : ElemSemS B K V den (fun S => S = [])) (jops : ElemDisj B K)
    (jsem : ElemDisjSem B K V den (fun S => S = [])) {n : Nat} (hn : K + 4 ≤ n) (a : String) {v : Term} (hv : Ty v)
    {X : List (Term × Term)} {b : Term} (hb : mapLookup X (.atom "map") = some b) (fb : MField B b)
    (hM : sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 3 ≤ M) :
    ∃ res, Elixir.Module.Types.Descr.«map_update_static/5» (D (n + 4)) (.map X)
        (.tuple #[Term.list [.atom a], .nil, .atom "nil", .nil, .nil])
        (.tuple #[.tuple #[.atom "constant", .tuple #[v, .atom "false"]], .atom "force"]) (.atom "true")
        (.atom "true") = .ok res ∧
      ((res = .atom "badmap" ∧ ∀ w, denMF B den b w = Bool.false) ∨
        ∃ T Y, res = .tuple #[T, Y, .nil, .atom "true"] ∧ (∃ w, denMF B den b w = Bool.true) ∧ F M T ∧
          (∀ x, den T x ↔ ∃ w, denMF B den b w = Bool.true ∧ w (.atom a) = some x) ∧
          PutField Ty den a (PutAt den v a) b Y) := by
  have pf : ∀ {lines : List Term} {Y : Term}, (∀ w, denMF B den b w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w) →
      PutMaps Ty den a (PutAt den v a) lines Y → PutField Ty den a (PutAt den v a) b Y := fun {lines Y} inB' h =>
    putMaps_field (fun w => by rw [← cv fb]; exact inB' w) h
  have st : ∀ {lines : List Term}, (∀ w, denMF B den b w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w) → ∀ {T : Term},
      (∀ x, den T x ↔ ∃ L ∈ lines, LongM den L a (some x)) →
      ∀ x, den T x ↔ ∃ w, denMF B den b w = Bool.true ∧ w (.atom a) = some x := fun {lines} inB' {T} sT x => by
    rw [sT]
    exact ⟨fun ⟨L, mL, w, hw, wa⟩ => ⟨w, (inB' w).mpr ⟨L, mL, hw⟩, wa⟩,
      fun ⟨w, hw, wa⟩ => by obtain ⟨L, mL, hL⟩ := (inB' w).mp hw; exact ⟨L, mL, w, hL, wa⟩⟩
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
      have hc : fcost [Term.tuple #[tag, fieldsTerm l, Term.list []]] + 1 ≤ M := by
        rw [fcost_cons, lineCost_eq]; simp [fcost]; omega
      obtain ⟨T, Y, rY, hT, sT, pY⟩ := updf_force_static_dnf ob mz obT mono inB subB sub ops cv resp hn a hv
        (.tuple #[.integer k, tag, fieldsTerm l]) _ hl hc
      have inB' : ∀ w, denMF B den (.tuple #[.integer k, tag, fieldsTerm l]) w = Bool.true ↔
          ∃ L ∈ [Term.tuple #[tag, fieldsTerm l, Term.list []]], InMLine den L w := fun w => by
        rw [sem]
        simp only [List.mem_singleton, exists_eq_left]
        exact ⟨fun h => inMLine_iff.mpr ⟨h, fun N mN => by simp at mN⟩, fun h => (inMLine_iff.mp h).1⟩
      refine ⟨_, ?_, Or.inr ⟨T, Y, rfl, ⟨w₀, (sem w₀).mpr h₀⟩, hT, st inB' sT, pf inB' pY⟩⟩
      unfold Elixir.Module.Types.Descr.«map_update_static/5»
      simp [getMapKeys_single, hb, Elixir.Module.Types.Descr.«map_leaf_empty?/1»,
        Elixir.Module.Types.Descr.«map_line_empty?/3», run, Lynx.Term.isMember, boolAtom]
      simpa [Term.list] using rY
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
      obtain ⟨T, Y, rY, hT, sT, pY⟩ := updf_force_static_dnf ob mz obT mono inB subB sub ops cv resp hn a hv b (L :: rest)
        hl (by omega)
      obtain ⟨w₀, h₀⟩ := (hl L List.mem_cons_self).2
      refine ⟨_, ?_, Or.inr ⟨T, Y, rfl, ⟨w₀, (inBd w₀).mpr ⟨L, List.mem_cons_self, h₀⟩⟩, hT, st inBd sT,
        pf inBd pY⟩⟩
      unfold Elixir.Module.Types.Descr.«map_update_static/5»
      rcases wb.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h', lit, c, u, d, rfl⟩
      · simpa [getMapKeys_single, hb, rl, Term.list] using rY
      · simpa [getMapKeys_single, hb, rl, Term.list] using rY
      · exact absurd ⟨_, _, _, rfl⟩ three
      · simpa [getMapKeys_single, hb, rl, Term.list] using rY

end

/-! `map_update/5` forcing a constant at an atom key of a static map type of a group. -/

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

/-- `map_update_unchecked/4` forcing a constant at an atom key of a static map type of a group and returning the old
values: `:badmap` on types not only of maps, otherwise the values at the key of the maps of its map field, in the top
level, and the maps of the put. -/
theorem g_force_map {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sD : mapLookup X (.atom "dynamic") = none) (a : String) {v : Term} (hv : Ty v)
    (hM : ∀ b, mapLookup X (.atom "map") = some b → sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 3 ≤ M)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 8 ≤ m) :
    ∃ res, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X)
        (.tuple #[Term.list [.atom a], .nil, .atom "nil", .nil, .nil])
        (.tuple #[.tuple #[.atom "constant", .tuple #[v, .atom "false"]], .atom "force"]) (.atom "true") = .ok res ∧
      ((res = .atom "badmap" ∧ ¬MOnlyT Nd Tp X) ∨
        ∃ T Y b, res = .tuple #[T, Y, .nil] ∧ MOnlyT Nd Tp X ∧ mapLookup X (.atom "map") = some b ∧
          MField (TDA Nd L N n) b ∧ F M T ∧
          (∀ x, TDen Nd Ty T x ↔ ∃ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true ∧ w (.atom a) = some x) ∧
          PutField Ty (TDen Nd Ty) a (PutAt (TDen Nd Ty) v a) b Y) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 8 := ⟨m - 8, by omega⟩
  obtain ⟨ob, -, -, -, resp⟩ := fetch_base pl sp sp' up tr mapC mono inF sub (fun i hi => ops [] i hi) lift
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
      obtain ⟨res, run, ⟨rfl, emp⟩ | ⟨T, Y, rfl, ⟨w₀, hw₀⟩, hT, sT, pY⟩⟩ := updf_force_update_static ob' mz obT' mono inB
        subB sub ops' cv resp esem jops jsem (n := k + 4) (by omega) a hv hb fb (hM b hb)
      · refine ⟨.atom "badmap", ?_, Or.inl ⟨rfl, fun h => ?_⟩⟩
        · simp [key, mo, run, Lynx.Except.andAlso, bad, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»]
        · obtain ⟨-, w, hw⟩ := only.mp h
          rw [emp w] at hw; cases hw
      · refine ⟨_, ?_, Or.inr ⟨T, Y, b, rfl, only.mpr ⟨restE, w₀, hw₀⟩, rfl, fb, hT, sT, pY⟩⟩
        simp [key, mo, run, Lynx.Except.andAlso, Lynx.Term.isMember]
    · rw [bp_false.mpr restE] at mo
      refine ⟨.atom "badmap", ?_, Or.inl ⟨rfl, fun h => restE (only.mp h).1⟩⟩
      simp [key, mo, Lynx.Except.andAlso, bad, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1», boolAtom]

/-- `map_update/5` forcing a static value at a single atom key of a static map type of a group, returning the old
values (see `g_force_map`). -/
theorem g_update_force_map {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sD : mapLookup X (.atom "dynamic") = none) (a : String) {v : Term} (hv : Ty v)
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    (hM : ∀ b, mapLookup X (.atom "map") = some b → sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 3 ≤ M)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 8 ≤ m) :
    ∃ res, Elixir.Module.Types.Descr.«map_update/5» (D m) (.map X) (atomT a) v (.atom "force") (.atom "true") =
        .ok res ∧
      ((res = .atom "badmap" ∧ ¬MOnlyT Nd Tp X) ∨
        ∃ T Y b, res = .tuple #[T, Y, .nil] ∧ MOnlyT Nd Tp X ∧ mapLookup X (.atom "map") = some b ∧
          MField (TDA Nd L N n) b ∧ F M T ∧
          (∀ x, TDen Nd Ty T x ↔ ∃ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true ∧ w (.atom a) = some x) ∧
          PutField Ty (TDen Nd Ty) a (PutAt (TDen Nd Ty) v a) b Y) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨res, run, h⟩ := g_force_map pl sp sp' up tr mapC mono inF sub ops lift obT hX sD a hv hM hm
  refine ⟨res, ?_, h⟩
  unfold Elixir.Module.Types.Descr.«map_update/5»
  rcases sv with rfl | ⟨Z, rfl, sZ⟩
  · simp [Lynx.Term.isMember, Erlang.erlang.«is_boolean/1», Erlang.erlang.«=:=/2», split_one, run,
      Lynx.Term.getMapKeys]
  · simp [Lynx.Term.isMember, Erlang.erlang.«is_boolean/1», Erlang.erlang.«=:=/2», split_one, run,
      getMapKeys_single, sZ]

end

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty Tp : Term → Prop} {K Kp : Nat}
  (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
include sp sp' up tr

/-- Two results of puts of the same maps hold the same values in the class one up. -/
theorem updf_putField_same {a : String} {P : MW GW → Prop} {b Y Y' : Term} (h : PutField Ty (TDen Nd Ty) a P b Y)
    (h' : PutField Ty (TDen Nd Ty) a P b Y') (w : GW) : TDen Nd Tp Y w → TDen Nd Tp Y' w := by
  intro hw
  obtain ⟨w', hw', hp, ho⟩ := putField_den sp sp' up tr h w hw
  have hn : (gptW Tp Nd nodeExp w).1.1 = "map" := by
    obtain ⟨r, -, e, -⟩ := h
    rcases e with rfl | ⟨rfl, -⟩
    · exact ((single_gdw sp'.gc w).mp hw).1
    · rw [TDen, gdw_map_iff sp'.gc] at hw
      simp [mapLookup, dn_none] at hw
  exact putField_mem sp' h' hn hw' hp ho

end

theorem updf_splitKey_one (a : String) (κ : MKey) : SplitKey [.atom a] (.atom "nil") [] κ ↔ κ = .atom a := by
  cases κ with
  | atom s => simp [SplitKey]
  | dom k i => simp [SplitKey]

/-- Forcing a static value at an atom key of a static map type of a group gives the put, no errors, and the values
`map_get/2` gives at the key. -/
theorem g_update_force {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {map value : Term} (ct : Canonical map) (cv : Canonical value)
    (h : «arrows_static?/2» map (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true")) (a : String) :
    ∃ B, ∀ m, B ≤ m → ∃ resP, Elixir.Module.Types.Descr.«map_put_key/3» (D m) map (.atom a) value = .ok resP ∧
      (resP = .atom "badmap" ∨ ∃ Y T Y' G T', resP = .tuple #[.atom "ok", Y] ∧
        Elixir.Module.Types.Descr.«map_update/5» (D m) map (atomT a) value (.atom "force") (.atom "true") =
          .ok (.tuple #[T, Y', .nil]) ∧
        Elixir.Module.Types.Descr.«equal?/2» (D m) Y' Y = .ok (.atom "true") ∧
        Elixir.Module.Types.Descr.«map_get/2» (D m) map (atomT a) = .ok G ∧ «got/1» G = .ok T' ∧
        Elixir.Module.Types.Descr.«equal?/2» (D m) T T' = .ok (.atom "true")) := by
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_put_setup cn rn [map, value]
  obtain ⟨tT, st⟩ := arrows_static_tda cn mt (n + 1) h ct (hx _ (by simp))
  obtain ⟨tV, sV⟩ := arrows_static_tda cn mt n hv cv (hx _ (by simp))
  rcases st with rfl | ⟨X, rfl, sD⟩
  · exact ⟨0, fun m _ => ⟨_, by simp [Elixir.Module.Types.Descr.«map_put_key/3»], Or.inl rfl⟩⟩
  obtain ⟨K₀, pl⟩ := pkL (n + 1)
  obtain ⟨M₁, hM₁⟩ := put_bound X
  obtain ⟨M₂, hM₂⟩ := get_bound X [.atom a] [] (.atom "nil")
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, ops, lift, obT⟩ :=
    lev (n + 1 + 1) (M₁ + M₂ + 1)
  have tyV : Ty value := sub (inF (tda_mono (Nat.le_succ _) tV))
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kb + 8, fun m hm => ?_⟩
  obtain ⟨resP, runP, ⟨rfl, -⟩ | ⟨Y, b, rfl, onlyP, hb, fb, pY⟩⟩ := g_put_map pl sp sp' up tr mapC mono inF sub ops
    lift obT tT sD a tyV sV (fun b hb => by have := hM₁ b hb; omega) hm
  · exact ⟨_, runP, Or.inl rfl⟩
  obtain ⟨resU, runU, ⟨rfl, nU⟩ | ⟨T, Y', b', rfl, -, hb', -, hT, sT, pY'⟩⟩ := g_update_force_map pl sp sp' up tr
    mapC mono inF sub ops lift obT tT sD a tyV sV (fun b hb => by have := hM₁ b hb; omega) hm
  · exact absurd onlyP nU
  rw [hb] at hb'
  cases hb'
  have hk : Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) (atomT a) =
      .ok (splitT [.atom a] (.atom "nil") []) := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [split_one]; rfl
  have hs : SplitOk [.atom a] (.atom "nil") [] := ⟨by simp, Or.inl rfl, by simp, by simp⟩
  obtain ⟨G, runG, ⟨rfl, nG⟩ | ⟨rfl, -, b'', hb'', noKey⟩ | ⟨T', b'', rfl, hT', -, hb'', -, sT'⟩⟩ :=
    g_get pl sp sp' up tr mapC mono inF sub (fun i hi => ops [] i hi) lift tT sD hs
      (fun b R hb hR => by have := hM₂ b R hb hR; omega) (m := m) (by omega) hk
  · exact absurd onlyP nG
  · rw [hb] at hb''
    cases hb''
    have eqY := gT_eq_true sp' (putField_tp sp up mapC pY') (putField_tp sp up mapC pY) (m := m) (by omega)
      fun w => ⟨updf_putField_same sp sp' up tr pY' pY w, updf_putField_same sp sp' up tr pY pY' w⟩
    refine ⟨_, runP, Or.inr ⟨Y, T, Y', _, .map [], rfl, runU, eqY, runG,
      by simp [«got/1», Elixir.Module.Types.Descr.«none/0»], ?_⟩⟩
    refine gT_eq_true sp (sub hT) (sub (fN 0)) (m := m) (by omega) fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨w, hw, wa⟩ := (sT x).mp hx
      rw [noKey w hw _ ((updf_splitKey_one a _).mpr rfl)] at wa
      cases wa
    · exact absurd hx (obT.den_none x)
  · rw [hb] at hb''
    cases hb''
    have eqY := gT_eq_true sp' (putField_tp sp up mapC pY') (putField_tp sp up mapC pY) (m := m) (by omega)
      fun w => ⟨updf_putField_same sp sp' up tr pY' pY w, updf_putField_same sp sp' up tr pY pY' w⟩
    refine ⟨_, runP, Or.inr ⟨Y, T, Y', _, T', rfl, runU, eqY, runG, by simp [«got/1», pure, Except.pure], ?_⟩⟩
    refine gT_eq_true sp (sub hT) (sub hT') (m := m) (by omega) fun x => ?_
    rw [sT, sT']
    exact ⟨fun ⟨w, hw, wa⟩ => ⟨w, hw, _, (updf_splitKey_one a _).mpr rfl, wa⟩,
      fun ⟨w, hw, κ, hκ, wκ⟩ => by rw [(updf_splitKey_one a κ).mp hκ] at wκ; exact ⟨w, hw, wκ⟩⟩

end Elixir.STTDescrProofsTest.Nest
