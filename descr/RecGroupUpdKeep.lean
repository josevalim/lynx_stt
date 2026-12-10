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

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update/5` with `:keep` and `:reject` of a static value at a single atom key of a static map type of a recursive
group: the phase-1 keep chain (`ListsRukeymerge`) over an `OptBase` for the lines and leveled classes for the unions
of the old fields and of the rests. -/

section
variable {E : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}

/-- The final fold of `map_update_project_pair/5`: pairs whose old type has values give the new field with their rest,
optional ones the absent field. -/
theorem updk_upd_fold (ob : OptBase E V den K) {n : Nat} (hn : K ≤ n) (a : String) {v : Term} (keep : Bool)
    (Q' : List Term) (hQ : MQOk E den Q') (kQ : KeepsQ (LitA E a) Q')
    (opt : ∀ q ∈ Q', ∀ t b, q = .tuple #[.tuple #[t, .atom "true"], b] → keep = Bool.true)
    (acc : List Term) (ha : UpdQ E a (.tuple #[v, .atom "false"]) keep acc) :
    ∃ Qf, Erlang.lists.«foldl/3» (D (n + 1))
        (.function false "Elixir.Module.Types.Descr" "-map_update_project_pair/5-fun-0-" 2 #[.tuple #[v, .atom "false"]])
        (Term.list acc) (Term.list Q') = .ok (Term.list Qf) ∧ UpdQ E a (.tuple #[v, .atom "false"]) keep Qf ∧
      (∀ u, WithF E den (.tuple #[v, .atom "false"]) Qf u ↔
        WithF E den (.tuple #[v, .atom "false"]) acc u ∨ ∃ x, MInPairs E den Q' (some x) u) ∧
      (∀ u, WithF E den absF Qf u ↔ WithF E den absF acc u ∨ MInPairs E den Q' none u) ∧
      Qf.length ≤ acc.length + 2 * Q'.length := by
  obtain ⟨r, ⟨Qf, rfl, uQ, sN, sA, lQ⟩, run⟩ := foldl_rel_at (m := n + 1) "Elixir.Module.Types.Descr"
    "-map_update_project_pair/5-fun-0-" #[.tuple #[v, .atom "false"]]
    (fun pre r => ∃ Qf, r = Term.list Qf ∧ UpdQ E a (.tuple #[v, .atom "false"]) keep Qf ∧
      (∀ u, WithF E den (.tuple #[v, .atom "false"]) Qf u ↔
        WithF E den (.tuple #[v, .atom "false"]) acc u ∨ ∃ x, MInPairs E den pre (some x) u) ∧
      (∀ u, WithF E den absF Qf u ↔ WithF E den absF acc u ∨ MInPairs E den pre none u) ∧
      Qf.length ≤ acc.length + 2 * pre.length) Q'
    (fun pre q r mq ⟨Qf, er, uQ, sN, sA, lQ⟩ => by
      subst er
      obtain ⟨f, b, rfl, ⟨t, o, rfl, ht⟩, fb, nb⟩ := hQ q mq
      obtain ⟨f', b', e', okb⟩ := kQ _ mq
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e'
      obtain ⟨-, rfl⟩ := e'
      obtain ⟨eb, re, se⟩ := ob.empty1 (m := n) hn ht
      let Q₁ := (if o then [Term.tuple #[absF, b]] else []) ++
        ((if eb then [] else [Term.tuple #[.tuple #[v, .atom "false"], b]]) ++ Qf)
      have keepO : o = Bool.true → keep = Bool.true := fun h => opt _ mq t b (by subst h; rfl)
      refine ⟨Term.list Q₁, ⟨Q₁, rfl, fun q' mq' => ?_, fun u => ?_, fun u => ?_, by
        simp only [Q₁, List.length_append, List.length_singleton]; cases o <;> cases eb <;> simp <;> omega⟩, ?_⟩
      · simp only [Q₁, List.mem_append] at mq'
        rcases mq' with mq' | mq' | mq'
        · cases o
          · simp at mq'
          · simp at mq'; subst mq'; exact ⟨absF, b, rfl, Or.inr ⟨keepO rfl, rfl⟩, fb, okb⟩
        · cases eb
          · simp at mq'; subst mq'; exact ⟨_, b, rfl, Or.inl rfl, fb, okb⟩
          · simp at mq'
        · exact uQ q' mq'
      · have pin : ∀ x, MInPairs E den [.tuple #[.tuple #[t, boolAtom o], b]] (some x) u ↔
            den t x ∧ denMF E den b u = Bool.true := fun x => by
          simp only [MInPairs, List.mem_singleton, exists_eq_left, mpairIn_iff, fieldSem_mk]; simp
        have mid : WithF E den (.tuple #[v, .atom "false"])
            (if eb then [] else [Term.tuple #[.tuple #[v, .atom "false"], b]]) u ↔
            ∃ x, den t x ∧ denMF E den b u = Bool.true := by
          cases eb
          · simp only [Bool.false_eq_true, ↓reduceIte, withF_single]
            obtain ⟨x, hx⟩ : ∃ x, den t x := Classical.byContradiction fun h => by
              have := se.mpr fun v hv => h ⟨v, hv⟩
              cases this
            exact ⟨fun ⟨_, h⟩ => ⟨x, hx, h⟩, fun ⟨_, _, h⟩ => ⟨trivial, h⟩⟩
          · simp only [↓reduceIte]
            exact ⟨fun h => absurd h withF_nil, fun ⟨x, hx, _⟩ => absurd hx (se.mp rfl x)⟩
        have first : ¬WithF E den (.tuple #[v, .atom "false"]) (if o then [Term.tuple #[absF, b]] else []) u := by
          cases o
          · exact withF_nil
          · simp only [↓reduceIte, withF_single]; exact fun ⟨h, _⟩ => new_ne_absF h
        simp only [Q₁, withF_append, sN, mInPairs_append, pin]
        constructor
        · rintro (h | h | h | h)
          · exact absurd h first
          · exact Or.inr ⟨_, Or.inr ((mid.mp h).choose_spec)⟩
          · exact Or.inl h
          · obtain ⟨x, hx⟩ := h; exact Or.inr ⟨x, Or.inl hx⟩
        · rintro (h | ⟨x, h | h⟩)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr ⟨x, h⟩))
          · exact Or.inr (Or.inl (mid.mpr ⟨x, h⟩))
      · have pin : MInPairs E den [.tuple #[.tuple #[t, boolAtom o], b]] none u ↔
            o = Bool.true ∧ denMF E den b u = Bool.true := by
          simp only [MInPairs, List.mem_singleton, exists_eq_left, mpairIn_iff, fieldSem_mk]; simp
        have mid : ¬WithF E den absF (if eb then [] else [Term.tuple #[.tuple #[v, .atom "false"], b]]) u := by
          cases eb
          · simp only [Bool.false_eq_true, ↓reduceIte, withF_single]; exact fun ⟨h, _⟩ => new_ne_absF h.symm
          · exact withF_nil
        have first : WithF E den absF (if o then [Term.tuple #[absF, b]] else []) u ↔
            o = Bool.true ∧ denMF E den b u = Bool.true := by
          cases o
          · simp [withF_nil]
          · simp only [↓reduceIte, withF_single]
        simp only [Q₁, withF_append, sA, mInPairs_append, pin, first]
        constructor
        · rintro (h | h | h | h)
          · exact Or.inr (Or.inr h)
          · exact absurd h mid
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · rintro (h | h | h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inl h
      · rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_project_pair/5-fun-0-/2».pure]
        cases o <;> cases eb <;>
          simp [Elixir.Module.Types.Descr.«-map_update_project_pair/5-fun-0-/3», re, Lynx.Term.isMember, boolAtom, Q₁, absF,
            Term.list])
    (Term.list acc) ⟨acc, rfl, ha, fun u => by simp [MInPairs], fun u => by simp [MInPairs], by simp⟩
  exact ⟨Qf, run, uQ, sN, sA, lQ⟩

/-- `map_update_project_pair/5` updates the maps of a pair minus negated pairs whose key holds a value, and with
`keep_absent?`, keeps those without the key. -/
theorem updk_project5 (ob : OptBase E V den K) (mz : MapEx E V den (K + 4)) {n : Nat} (hn : K + 4 ≤ n) (a : String) (P : List Term)
    (hP : ∀ p ∈ P, MPairOk E p ∧ RestOk E den a p) {t : Term} {o : Bool} {rest : Term} (ht : E t)
    (hr : MField E rest) (orest : OField (LitA E a) rest) (nr : ∃ w, denMF E den rest w = Bool.true)
    {v : Term} (hv : E v) (vne : ∃ x, den v x) (keep : Bool) :
    ∃ Q, Elixir.Module.Types.Descr.«map_update_project_pair/5» (D (n + 2)) (Term.list P) (.tuple #[t, boolAtom o]) rest
        (.tuple #[v, .atom "false"]) (boolAtom keep) = .ok (Term.list Q) ∧
      UpdQ E a (.tuple #[v, .atom "false"]) keep Q ∧
      (∀ u, WithF E den (.tuple #[v, .atom "false"]) Q u ↔
        ∃ x, den t x ∧ denMF E den rest u = Bool.true ∧ ∀ p ∈ P, ¬MPairIn E den p (some x) u) ∧
      (∀ u, WithF E den absF Q u ↔
        keep = Bool.true ∧ o = Bool.true ∧ denMF E den rest u = Bool.true ∧ ∀ p ∈ P, ¬MPairIn E den p none u) ∧
      Q.length ≤ 2 + 2 * 2 ^ P.length := by
  have hP' : ∀ p ∈ P, MPairOk E p := fun p mp => (hP p mp).1
  have kP : KeepsQ (LitA E a) P := fun p mp => by
    obtain ⟨⟨f, b, e, -, fb⟩, f', k', ntag, nl, e', -, -, na, -⟩ := hP p mp
    subst e'
    simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨_, _, rfl, oField_litA fb na⟩
  obtain ⟨b₀, rb₀, sb₀⟩ := field_empty_valO (den := den) ob (m := n + 2) (by omega) (putFieldV hv)
  have b₀f : b₀ = Bool.false := by
    cases b₀
    · rfl
    · obtain ⟨x, hx⟩ := vne
      exact absurd ((putField_sem (some x)).mpr ⟨x, rfl, hx⟩) (sb₀.mp rfl (some x))
  subst b₀f
  obtain ⟨e, re, se⟩ := ob.empty1 (m := n + 2) (by omega) ht
  obtain ⟨s₁, rs₁, ss₁⟩ := mkeeps_sndO (den := den) ob (m := n + 1) (by omega) P hP' (field := .tuple #[t, .atom "false"])
    ⟨t, Bool.false, rfl, ht⟩
  have hA : FieldValue E absF := ⟨.map [], Bool.true, rfl, ob.none⟩
  obtain ⟨s₂, rs₂, ss₂⟩ := mkeeps_sndO (den := den) ob (m := n + 1) (by omega) P hP' hA
  -- The shortcuts: the full rest with the new field, and with the absent field.
  let s₁₇ := !e && s₁
  let s₂₇ := keep && o && s₂
  let t₂ := if s₁₇ then Term.map [] else t
  let o₂ := if s₂₇ then Bool.false else (keep && o)
  let pairs₁ := (if s₂₇ then [Term.tuple #[absF, rest]] else []) ++
    (if s₁₇ then [Term.tuple #[.tuple #[v, .atom "false"], rest]] else [])
  have ht₂ : E t₂ := by simp only [t₂]; split; exact ob.none; exact ht
  obtain ⟨fe, rfe, sfe⟩ := field_empty_valO (den := den) ob (m := n + 2) (by omega) (⟨t₂, o₂, rfl, ht₂⟩ : FieldValue E _)
  obtain ⟨Q', rQ', qQ', kQ', fQ', lQ', sQ'⟩ := mproject_pairsO ob mz hn P hP' ⟨t₂, o₂, rfl, ht₂⟩ hr nr
  have up₁ : UpdQ E a (.tuple #[v, .atom "false"]) keep pairs₁ := by
    intro q mq
    simp only [pairs₁, List.mem_append] at mq
    rcases mq with mq | mq
    · by_cases h : s₂₇
      · rw [ite_eq_left h] at mq; rw [List.mem_singleton] at mq; subst mq
        refine ⟨absF, rest, rfl, Or.inr ⟨?_, rfl⟩, hr, orest⟩
        simp only [s₂₇, Bool.and_eq_true] at h; exact h.1.1
      · rw [ite_eq_right h] at mq; simp at mq
    · by_cases h : s₁₇
      · rw [ite_eq_left h] at mq; rw [List.mem_singleton] at mq; subst mq
        exact ⟨_, rest, rfl, Or.inl rfl, hr, orest⟩
      · rw [ite_eq_right h] at mq; simp at mq
  have opt : ∀ q ∈ Q', ∀ t' b, q = .tuple #[.tuple #[t', .atom "true"], b] → keep = Bool.true := by
    intro q mq t' b eq
    obtain ⟨f, b', e', -, -, w, hw⟩ := qQ' q mq
    subst eq
    simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e'
    obtain ⟨rfl, rfl⟩ := e'
    have := ((sQ' none w).mp ⟨_, mq, mpairIn_iff.mpr ⟨by
      rw [show (Term.atom "true") = boolAtom Bool.true from rfl, fieldSem_mk]; exact Or.inl ⟨rfl, rfl⟩, hw⟩⟩).1
    rw [fieldSem_mk] at this
    rcases this with ⟨-, h⟩ | ⟨x, h, -⟩
    · simp only [o₂] at h; split at h
      · cases h
      · simp only [Bool.and_eq_true] at h; exact h.1
    · cases h
  obtain ⟨Qf, rQf, uQf, sNf, sAf, lQf⟩ := updk_upd_fold ob (n := n + 1) (by omega) a keep Q' qQ' (kQ' _ orest kP) opt pairs₁ up₁
  have nonx : ∀ x, ¬den (.map []) x := fun x h => (none_fieldO (den := den) ob).2 (some x)
    (by rw [show (Term.atom "false") = boolAtom Bool.false from rfl, fieldSem_mk]; exact Or.inr ⟨x, rfl, h⟩)
  have pres₁ : ∀ u, WithF E den (.tuple #[v, .atom "false"]) pairs₁ u ↔ s₁₇ = Bool.true ∧
      denMF E den rest u = Bool.true := fun u => by
    simp only [pairs₁, withF_append]
    have h₁ : ¬WithF E den (.tuple #[v, .atom "false"]) (if s₂₇ then [Term.tuple #[absF, rest]] else []) u := by
      by_cases h : s₂₇
      · simp only [h, ↓reduceIte, withF_single]; exact fun ⟨e, _⟩ => new_ne_absF e
      · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact withF_nil
    by_cases h : s₁₇
    · simp only [h, ↓reduceIte, withF_single, true_and]; exact ⟨fun h' => h'.elim (absurd · h₁) id, Or.inr⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte, false_and, iff_false]
      exact fun h' => h'.elim h₁ withF_nil
  have abs₁ : ∀ u, WithF E den absF pairs₁ u ↔ s₂₇ = Bool.true ∧ denMF E den rest u = Bool.true := fun u => by
    simp only [pairs₁, withF_append]
    have h₂ : ¬WithF E den absF (if s₁₇ then [Term.tuple #[.tuple #[v, .atom "false"], rest]] else []) u := by
      by_cases h : s₁₇
      · simp only [h, ↓reduceIte, withF_single]; exact fun ⟨e, _⟩ => new_ne_absF e.symm
      · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact withF_nil
    by_cases h : s₂₇
    · simp only [h, ↓reduceIte, withF_single, true_and]; exact ⟨fun h' => h'.elim id (absurd · h₂), Or.inl⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte, false_and, iff_false]
      try exact fun h' => h'.elim withF_nil h₂
  have f₂ : ∀ y, FieldSem den (.tuple #[t₂, boolAtom o₂]) y ↔
      (∃ x, y = some x ∧ s₁₇ = Bool.false ∧ den t x) ∨ (y = none ∧ o₂ = Bool.true) := fun y => by
    rw [fieldSem_mk]
    by_cases h : s₁₇
    · simp only [t₂, h, ↓reduceIte]
      constructor
      · rintro (⟨rfl, h'⟩ | ⟨x, rfl, hx⟩)
        · exact Or.inr ⟨rfl, h'⟩
        · exact absurd hx (nonx x)
      · rintro (⟨x, -, e, -⟩ | ⟨rfl, h'⟩)
        · cases e
        · exact Or.inl ⟨rfl, h'⟩
    · simp only [t₂, h, Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro (⟨rfl, h'⟩ | ⟨x, rfl, hx⟩)
        · exact Or.inr ⟨rfl, h'⟩
        · exact Or.inl ⟨x, rfl, by simp, hx⟩
      · rintro (⟨x, rfl, -, hx⟩ | ⟨rfl, h'⟩)
        · exact Or.inr ⟨x, rfl, hx⟩
        · exact Or.inl ⟨rfl, h'⟩
  -- The witness of the first shortcut: a value of the old type outside every negated pair.
  have short₁ : s₁₇ = Bool.true → ∃ x, den t x ∧ ∀ u, ∀ p ∈ P, ¬MPairIn E den p (some x) u := fun h => by
    simp only [s₁₇, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨o₀, h₀, out⟩ := ss₁.mp h.2
    obtain ⟨x, rfl, hx⟩ := (putField_sem o₀).mp h₀
    exact ⟨x, hx, fun u p mp ⟨f, nb, e, hf, _⟩ => out p mp f nb e hf⟩
  have short₂ : s₂₇ = Bool.true → keep = Bool.true ∧ o = Bool.true ∧ ∀ u, ∀ p ∈ P, ¬MPairIn E den p none u := by
    intro h
    simp only [s₂₇, Bool.and_eq_true] at h
    obtain ⟨o₀, h₀, out⟩ := ss₂.mp h.2
    rw [absF, delField_semO ob] at h₀
    subst h₀
    exact ⟨h.1.1, h.1.2, fun u p mp ⟨f, nb, e, hf, _⟩ => out p mp f nb e hf⟩
  have lp₁ : pairs₁.length ≤ 2 := by
    simp only [pairs₁, List.length_append]; split <;> split <;> simp
  refine ⟨if fe then pairs₁ else Qf, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 4
  · cases fe
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have := Nat.mul_le_mul_left 2 lQ'
      omega
    · simp only [↓reduceIte]; omega
  · unfold Elixir.Module.Types.Descr.«map_update_project_pair/5»
    have rs₁ : Elixir.Module.Types.Descr.«map_pair_projection_keeps_full_snd?/2» (D (n + 2)) (Term.list P)
        (.tuple #[t, .atom "false"]) = .ok (boolAtom s₁) := rs₁
    have rs₂ : Elixir.Module.Types.Descr.«map_pair_projection_keeps_full_snd?/2» (D (n + 2)) (Term.list P)
        absF = .ok (boolAtom s₂) := rs₂
    simp only [s₁₇, s₂₇, t₂, o₂, pairs₁, absF] at rfe rQ' rQf rs₂
    clear ss₁ ss₂ sQ' sNf sAf se sfe sb₀ uQf up₁ opt qQ' kQ' fQ' hP hP' kP
    cases fe <;> cases e <;> cases s₁ <;> cases keep <;> cases o <;> cases s₂ <;>
      simp only [Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil, boolAtom, s₁₇, s₂₇, pairs₁,
        List.cons_append, Term.list] at rfe rQ' rQf rs₁ rs₂ ⊢ <;>
      simp [rb₀, re, rs₁, rs₂, rfe, rQ', rQf, Lynx.Term.isMember, boolAtom, Lynx.Except.andAlso, absF]
  · cases fe
    · exact uQf
    · exact up₁
  · intro u
    cases fe
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [sNf, pres₁]
      constructor
      · rintro (⟨h, hr⟩ | ⟨x, hx⟩)
        · obtain ⟨x, hx, out⟩ := short₁ h
          exact ⟨x, hx, hr, fun p mp => out u p mp⟩
        · obtain ⟨hf, hr, out⟩ := (sQ' _ u).mp hx
          obtain ⟨x', e, -, hx'⟩ | ⟨e, -⟩ := (f₂ _).mp hf
          · obtain rfl : x = x' := Option.some.inj e
            exact ⟨x, hx', hr, out⟩
          · cases e
      · rintro ⟨x, hx, hr, out⟩
        by_cases h : s₁₇
        · exact Or.inl ⟨h, hr⟩
        · exact Or.inr ⟨x, (sQ' _ u).mpr ⟨(f₂ _).mpr (Or.inl ⟨x, rfl, by simpa using h, hx⟩), hr, out⟩⟩
    · simp only [↓reduceIte]
      rw [pres₁]
      constructor
      · rintro ⟨h, hr⟩
        obtain ⟨x, hx, out⟩ := short₁ h
        exact ⟨x, hx, hr, fun p mp => out u p mp⟩
      · rintro ⟨x, hx, hr, out⟩
        by_cases h : s₁₇
        · exact ⟨h, hr⟩
        · exact absurd ((f₂ _).mpr (Or.inl ⟨x, rfl, by simpa using h, hx⟩)) (sfe.mp rfl (some x))
  · intro u
    have o₂e : o₂ = Bool.true ↔ s₂₇ = Bool.false ∧ keep = Bool.true ∧ o = Bool.true := by
      simp only [o₂]
      by_cases h : s₂₇
      · simp [h]
      · simp only [h, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, true_and]; try simpa using h
    cases fe
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [sAf, abs₁]
      constructor
      · rintro (⟨h, hr⟩ | hx)
        · obtain ⟨hk, ho, out⟩ := short₂ h
          exact ⟨hk, ho, hr, fun p mp => out u p mp⟩
        · obtain ⟨hf, hr, out⟩ := (sQ' _ u).mp hx
          obtain ⟨x, e, -⟩ | ⟨-, h⟩ := (f₂ _).mp hf
          · cases e
          · obtain ⟨-, hk, ho⟩ := o₂e.mp h
            exact ⟨hk, ho, hr, out⟩
      · rintro ⟨hk, ho, hr, out⟩
        by_cases h : s₂₇
        · exact Or.inl ⟨h, hr⟩
        · exact Or.inr ((sQ' _ u).mpr ⟨(f₂ _).mpr (Or.inr ⟨rfl, o₂e.mpr ⟨by simpa using h, hk, ho⟩⟩), hr, out⟩)
    · simp only [↓reduceIte]
      rw [abs₁]
      constructor
      · rintro ⟨h, hr⟩
        obtain ⟨hk, ho, out⟩ := short₂ h
        exact ⟨hk, ho, hr, fun p mp => out u p mp⟩
      · rintro ⟨hk, ho, hr, out⟩
        by_cases h : s₂₇
        · exact ⟨h, hr⟩
        · exact absurd ((f₂ _).mpr (Or.inr ⟨rfl, o₂e.mpr ⟨by simpa using h, hk, ho⟩⟩)) (sfe.mp rfl none)

end



/-! Puts into BDDs keep the class of their literals. -/

section
variable {C : Term → Prop}

/-- `map_put_key_bdd/5` keeps a class of literals whose leaf puts keep it. -/
theorem updk_put_bdd_cls (a : String) {v ov : Term}
    (leafC : ∀ {lit}, MLit C lit → Lacks a lit → ∃ lit',
      Elixir.Module.Types.Descr.«map_put_key_leaf/4» lit (.atom a) v ov = .ok lit' ∧ MLit C lit' ∧ IsLeaf lit')
    (topC : ∀ k : Int, ∃ lit', Elixir.Module.Types.Descr.«map_put_key_leaf/4» (.tuple #[.integer k, .atom "open", .nil])
      (.atom a) v ov = .ok lit' ∧ MLit C lit' ∧ IsLeaf lit') :
    ∀ (ok : Term → Prop) (r : Term), Bdd ok r → (∀ t, ok t → MLit C t ∧ Lacks a t) → ∀ p,
      ∃ r', Elixir.Module.Types.Descr.«map_put_key_bdd/5» r (.atom a) v ov (boolAtom p) = .ok r' ∧
        Bdd (MLit C) r' := by
  refine Bdd.induction (P := fun ok r => (∀ t, ok t → MLit C t ∧ Lacks a t) → ∀ p,
    ∃ r', Elixir.Module.Types.Descr.«map_put_key_bdd/5» r (.atom a) v ov (boolAtom p) = .ok r' ∧ Bdd (MLit C) r')
    ?_ ?_ ?_ ?_
  · intro ok _ p
    cases p
    · obtain ⟨lit', run, ml', il'⟩ := topC 61102469
      refine ⟨lit', ?_, by obtain ⟨k, x, y, rfl⟩ := il'; exact Bdd.leaf_iff.mpr ml'⟩
      simp [Elixir.Module.Types.Descr.«map_put_key_bdd/5», boolAtom, run]
    · refine ⟨.atom "bdd_top", ?_, Bdd.top⟩
      simp [Elixir.Module.Types.Descr.«map_put_key_bdd/5», boolAtom]
  · intro ok _ p
    refine ⟨.atom "bdd_bot", ?_, Bdd.bot⟩
    simp [Elixir.Module.Types.Descr.«map_put_key_bdd/5»]
  · intro ok k x y okl hok p
    obtain ⟨ml, la⟩ := hok _ okl
    obtain ⟨lit', run, ml', il'⟩ := leafC ml la
    refine ⟨lit', ?_, by obtain ⟨k, x, y, rfl⟩ := il'; exact Bdd.leaf_iff.mpr ml'⟩
    simp [Elixir.Module.Types.Descr.«map_put_key_bdd/5», run]
  · intro ok h lit c u d il okl _ _ _ ic iu id hok p
    obtain ⟨ml, la⟩ := hok _ okl
    have hok' : ∀ t, Above ok lit t → MLit C t ∧ Lacks a t := fun t ht => hok t ht.1
    obtain ⟨lit', rl, ml', il'⟩ := leafC ml la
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
variable {Ty C : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat} (obT : OptBase Ty V den K)
  (inc : ∀ {a}, C a → Ty a)
include obT inc

/-- `map_put_key_leaf/4` storing a required field of the class keeps literals of the class. -/
theorem updk_put_leaf (a : String) {v : Term} (hv : C v) {lit : Term} (hl : MLit C lit) (la : Lacks a lit) :
    ∃ lit', Elixir.Module.Types.Descr.«map_put_key_leaf/4» lit (.atom a) v (.atom "false") = .ok lit' ∧
      MLit C lit' ∧ IsLeaf lit' := by
  obtain ⟨⟨k, tag, l, rfl, g, sl⟩, -, -⟩ := hl
  obtain ⟨k', l', runS, leaf, ml', -⟩ := store_leafL (den := den) obT inc g sl a (putFieldV hv)
  refine ⟨_, ?_, ml', ⟨k', tag, fieldsTerm l', rfl⟩⟩
  unfold Elixir.Module.Types.Descr.«map_put_key_leaf/4»
  simp [runS, leaf]

theorem updk_put_top (a : String) {v : Term} (hv : C v) (k : Int) :
    ∃ lit', Elixir.Module.Types.Descr.«map_put_key_leaf/4» (.tuple #[.integer k, .atom "open", .nil]) (.atom a)
        v (.atom "false") = .ok lit' ∧ MLit C lit' ∧ IsLeaf lit' := by
  have sl : FieldsV C [] := ⟨by simp, by simp⟩
  obtain ⟨k', l', runS, leaf, ml', -⟩ := store_leafL (den := den) obT inc (Or.inl rfl) sl a (putFieldV hv)
  refine ⟨_, ?_, ml', ⟨k', .atom "open", fieldsTerm l', rfl⟩⟩
  unfold Elixir.Module.Types.Descr.«map_put_key_leaf/4»
  have e : fieldsTerm ([] : List (Term × Term)) = .nil := rfl
  rw [e] at runS
  simp [runS, leaf]

/-- `map_put_key_leaf/4` storing an absent field keeps literals of a class holding the empty type. -/
theorem updk_del_leaf (hN : C (.map [])) (a : String) {lit : Term} (hl : MLit C lit) (la : Lacks a lit) :
    ∃ lit', Elixir.Module.Types.Descr.«map_put_key_leaf/4» lit (.atom a) (.map []) (.atom "true") = .ok lit' ∧
      MLit C lit' ∧ IsLeaf lit' := by
  obtain ⟨⟨k, tag, l, rfl, g, sl⟩, ntop, key⟩ := hl
  have hd : FieldValue C (.tuple #[.map [], .atom "true"]) := ⟨.map [], Bool.true, rfl, hN⟩
  by_cases closed : tag = .atom "closed"
  · subst closed
    refine ⟨_, ?_, ⟨⟨k, _, l, rfl, g, sl⟩, ntop, key⟩, ⟨k, _, _, rfl⟩⟩
    unfold Elixir.Module.Types.Descr.«map_put_key_leaf/4»
    simp [Erlang.erlang.«==/2»]
  · obtain ⟨k', l', runS, leaf, ml', -⟩ := store_leafL (den := den) obT inc g sl a hd
    refine ⟨_, ?_, ml', ⟨k', tag, fieldsTerm l', rfl⟩⟩
    unfold Elixir.Module.Types.Descr.«map_put_key_leaf/4»
    rcases g with rfl | rfl | ⟨dl, rfl, -⟩
    · simp [runS, leaf]
    · exact absurd rfl closed
    · have ne := fieldsTerm_ne_atom dl "closed"
      generalize fieldsTerm dl = T at ne runS leaf ⊢
      split
      · rename_i h₁ _; exact absurd (tuple3_inj h₁).2.1 ne
      · simp [runS, leaf]

theorem updk_del_top (hN : C (.map [])) (a : String) (k : Int) :
    ∃ lit', Elixir.Module.Types.Descr.«map_put_key_leaf/4» (.tuple #[.integer k, .atom "open", .nil]) (.atom a)
        (.map []) (.atom "true") = .ok lit' ∧ MLit C lit' ∧ IsLeaf lit' := by
  have sl : FieldsV C [] := ⟨by simp, by simp⟩
  have hd : FieldValue C (.tuple #[.map [], .atom "true"]) := ⟨.map [], Bool.true, rfl, hN⟩
  obtain ⟨k', l', runS, leaf, ml', -⟩ := store_leafL (den := den) obT inc (Or.inl rfl) sl a hd
  refine ⟨_, ?_, ml', ⟨k', .atom "open", fieldsTerm l', rfl⟩⟩
  unfold Elixir.Module.Types.Descr.«map_put_key_leaf/4»
  have e : fieldsTerm ([] : List (Term × Term)) = .nil := rfl
  rw [e] at runS
  simp [runS, leaf]

end

section
variable {V : Type} {den : Term → V → Prop}

/-- The grouping fold of `map_update_named_key/5`. -/
theorem updk_group_fold {v : Term} (m : Nat) (pairs : List Term)
    (hp : ∀ q ∈ pairs, ∃ f b, q = .tuple #[f, b] ∧ UKey v f) :
    ∃ entries, Erlang.lists.«foldl/3» (D m) (.function false "Elixir.Module.Types.Descr" "-map_update_named_key/5-fun-1-" 2 #[])
        (.map []) (Term.list pairs) = .ok (.map entries) ∧ GInv v pairs entries ∧
      ∀ e ∈ entries, ∀ rs, e.2 = Term.list rs → rs.length ≤ pairs.length := by
  obtain ⟨r, ⟨-, entries, rfl, inv, len⟩, run⟩ := foldl_rel_at (m := m) "Elixir.Module.Types.Descr"
    "-map_update_named_key/5-fun-1-" #[]
    (fun pre r => (∀ q ∈ pre, ∃ f b, q = .tuple #[f, b] ∧ UKey v f) ∧ ∃ entries, r = .map entries ∧ GInv v pre entries ∧
      ∀ e ∈ entries, ∀ rs, e.2 = Term.list rs → rs.length ≤ pre.length)
    pairs
    (fun pre q r mq ⟨kp, entries, er, ⟨h₁, h₂⟩, h₃⟩ => by
      subst er
      obtain ⟨f, b, rfl, kf⟩ := hp q mq
      rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_named_key/5-fun-1-/2».pure]
      -- The rests already grouped under the field, if any.
      obtain ⟨rs, hl, hrs, lrs⟩ : ∃ rs : List Term, (mapLookup entries f = some (Term.list rs) ∨
          (mapLookup entries f = none ∧ rs = [])) ∧ (∀ b' ∈ rs, Term.tuple #[f, b'] ∈ pre) ∧ rs.length ≤ pre.length := by
        cases hlk : mapLookup entries f with
        | none => exact ⟨[], Or.inr ⟨rfl, rfl⟩, by simp, by simp⟩
        | some val =>
          obtain ⟨e, me, ee, rfl⟩ : ∃ e ∈ entries, compareExact (fuel f e.1) f e.1 = .eq ∧ e.2 = val := by
            simp only [mapLookup, Option.map_eq_some_iff, equalExact_eq_decide] at hlk
            obtain ⟨e, he, rfl⟩ := hlk
            exact ⟨e, List.mem_of_find?_eq_some he, by simpa using List.find?_some he, rfl⟩
          obtain ⟨ke, rs, hv, hb⟩ := h₁ e me
          have : e.1 = f := Classical.byContradiction fun ne => keyed_apart ke kf ne ee
          rw [this] at hb
          exact ⟨rs, Or.inl (by rw [hv]), hb, h₃ e me rs hv⟩
      refine ⟨Term.map (mapPut f (Term.list (b :: rs)) entries), ⟨fun q' mq' => ?_, _, rfl, ⟨fun e me => ?_,
        fun g b' mb => ?_⟩, fun e me rs' he => ?_⟩, ?_⟩
      rotate_left 3
      · have unl : ∀ {xs ys : List Term}, Term.list xs = Term.list ys → xs = ys := fun h => by
          have := congrArg Term.properList? h
          simpa [Term.properList?_list] using this
        simp only [List.length_append, List.length_singleton]
        rcases mem_mapPut_cases me with rfl | me | ⟨-, -, e2⟩
        · obtain rfl := unl he; simp; omega
        · have := h₃ e me rs' he; omega
        · rw [e2] at he; obtain rfl := unl he; simp; omega
      rotate_left 1
      · rcases List.mem_append.mp mq' with mq' | mq'
        · exact kp q' mq'
        · rw [List.mem_singleton] at mq'; exact ⟨f, b, mq', kf⟩
      · rcases mem_mapPut_cases me with rfl | me | ⟨⟨w, mw⟩, qe, e2⟩
        · refine ⟨kf, b :: rs, rfl, fun b'' mb'' => ?_⟩
          rcases List.mem_cons.mp mb'' with rfl | mb''
          · exact List.mem_append_right _ (List.mem_singleton_self _)
          · exact List.mem_append_left _ (hrs b'' mb'')
        · obtain ⟨ke, rs', hv, hb⟩ := h₁ e me
          exact ⟨ke, rs', hv, fun b'' mb'' => List.mem_append_left _ (hb b'' mb'')⟩
        · obtain ⟨ke, -, -, -⟩ := h₁ _ mw
          have same : e.1 = f := Classical.byContradiction fun ne => keyed_apart ke kf ne qe
          refine ⟨ke, b :: rs, e2, fun b'' mb'' => ?_⟩
          rw [same]
          rcases List.mem_cons.mp mb'' with rfl | mb''
          · exact List.mem_append_right _ (List.mem_singleton_self _)
          · exact List.mem_append_left _ (hrs b'' mb'')
      · rcases List.mem_append.mp mb with mb | mb
        · obtain ⟨f', b'', e', kg⟩ := kp _ mb
          simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e'
          obtain ⟨rfl, rfl⟩ := e'
          obtain ⟨rs₀, hl₀, mb₀⟩ := h₂ g b' mb
          by_cases e : f = g
          · subst e
            rcases hl with hl | ⟨hl, -⟩
            · rw [hl₀] at hl
              have e₁ := congrArg Term.properList? (Option.some.inj hl)
              simp only [Term.properList?_list, Option.some.injEq] at e₁
              exact ⟨b :: rs, lookup_same, List.mem_cons_of_mem _ (e₁ ▸ mb₀)⟩
            · rw [hl₀] at hl; cases hl
          · exact ⟨rs₀, by rw [lookup_other kf kg e, hl₀], mb₀⟩
        · rw [List.mem_singleton] at mb
          simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at mb
          rw [mb.1, mb.2]
          exact ⟨b :: rs, lookup_same, List.mem_cons_self⟩
      · rcases hl with hl | ⟨hl, rfl⟩
        · have found : (entries.find? fun entry => decide (compareExact (fuel f entry.1) f entry.1 = .eq)).isSome := by
            simp only [mapLookup, Option.map_eq_some_iff, equalExact_eq_decide] at hl
            obtain ⟨e, he, -⟩ := hl
            simp [he]
          simp [Elixir.Module.Types.Descr.«-map_update_named_key/5-fun-1-/2», getMapKeys_single, hl,
            Erlang.erlang.«is_map/1», Erlang.maps.«update/3», found, Term.list]
        · simp [Elixir.Module.Types.Descr.«-map_update_named_key/5-fun-1-/2», getMapKeys_single, hl,
            Erlang.maps.«put/3», Term.list])
    (.map []) ⟨by simp, [], rfl, ⟨by simp, by simp⟩, by simp⟩
  exact ⟨entries, run, inv, len⟩


end

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4)) (obT : OptBase Ty V den K)
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inB : ∀ {a}, B a → F 0 a) (subB : ∀ {a}, B a → Ty a)
  (sub : ∀ {i a}, F i a → Ty a) (ops : ∀ S i, i < M → OptUAt (F i) (F i) (F (i + 1)) V den K S)
  (cv : ∀ {x}, MField B x → ∀ w, denMF B den x w = denMF Ty den x w)
  (resp : ∀ {i j e e' v}, F i e → F j e' → compare (fuel e e') e e' = .eq → den e' v → den e v)
include ob mz obT mono inB subB sub ops cv resp

/-- `map_split_key_line/5` on a non-empty line: the field of the key, the rest of the literal without the key, the
negated literals split at the key, and the accumulated field united with the values at the key of the line's maps. -/
theorem updk_split_line {n : Nat} (hn : K + 4 ≤ n) (a : String) {tag : Term}
    {l : List (Term × Term)} {negs : List Term} (g : TagV B tag) (sl : FieldsV B l) (lits : ∀ N ∈ negs, MapLitV B N)
    (ne : ∃ w, InMLine den (.tuple #[tag, fieldsTerm l, Term.list negs]) w) {acc : Term} {j : Nat}
    (ha : FieldValue (F j) acc) (hj : j + lineCost (.tuple #[tag, fieldsTerm l, Term.list negs]) ≤ M) :
    ∃ (k : Int) (P : List Term) (acc' : Term),
      Elixir.Module.Types.Descr.«map_split_key_line/5» (D (n + 2)) tag (fieldsTerm l) (Term.list negs) (.atom a) acc =
        .ok (.tuple #[acc', fieldAt tag l a, .tuple #[.integer k, tag, fieldsTerm (eraseKey a l)], Term.list P]) ∧
      FieldValue (F (j + lineCost (.tuple #[tag, fieldsTerm l, Term.list negs]))) acc' ∧ P.length = negs.length ∧
      (∀ o, FieldSem den acc' o ↔ FieldSem den acc o ∨ LongM den (.tuple #[tag, fieldsTerm l, Term.list negs]) a o) ∧
      FieldValue B (fieldAt tag l a) ∧ MField B (.tuple #[.integer k, tag, fieldsTerm (eraseKey a l)]) ∧
      (∀ w, denMF B den (.tuple #[.integer k, tag, fieldsTerm (eraseKey a l)]) w = Bool.true ↔
        MSem den tag (eraseKey a l) w) ∧
      (∀ p ∈ P, MPairOk B p ∧ RestOk B den a p) ∧
      ∀ w, (∃ N ∈ negs, NSem den N w) ↔ ∃ p ∈ P, MPairIn B den p (w (.atom a)) (eraseK a w) := by
  obtain ⟨w₀, hw₀⟩ := ne
  obtain ⟨hm₀, hn₀⟩ := inMLine_iff.mp hw₀
  obtain ⟨k, run, ⟨f, b, ef', hf, hb⟩, rest, -⟩ := pop_pairO (den := den) ob g sl a
  simp only [Term.tuple.injEq] at ef'
  obtain ⟨rfl, rfl, -⟩ := ef'
  have split₀ := (msem_atO ob g l a w₀).mp hm₀
  rw [lineCost_eq] at hj ⊢
  by_cases nn : negs = []
  · subst nn
    obtain ⟨t₁, o₁, e₁, h₁⟩ := hf
    obtain ⟨t₂, o₂, e₂, h₂⟩ := ha
    obtain ⟨c, hc, rc, sc⟩ := field_opt_union_valU (den := den) (m := n + 2) (by omega) e₁ e₂
      (lvl_le mono (Nat.zero_le j) (inB h₁)) h₂ [] (ops [] j (by simp at hj; omega))
    refine ⟨k, [], .tuple #[c, boolAtom (o₁ || o₂)], ?_, ⟨c, _, rfl, lvl_le mono (by simp) hc⟩, rfl, fun o => ?_,
      ⟨t₁, o₁, e₁, h₁⟩, hb, rest, by simp, fun w => by simp⟩
    · simp [Elixir.Module.Types.Descr.«map_split_key_line/5», run, rc, Term.list]
    · rw [sc, or_comm]
      refine or_congr Iff.rfl ⟨fun ho => long_of_restO ob a g (P := []) (by simp) (fun w => by simp) ho split₀.2
        (by simp), ?_⟩
      rintro ⟨w, hw, rfl⟩
      exact ((msem_atO ob g l a w).mp (inMLine_iff.mp hw).1).1
  obtain ⟨N₀, negs₀, rfl⟩ : ∃ N₀ negs₀, negs = N₀ :: negs₀ := by
    cases negs with
    | nil => exact absurd rfl nn
    | cons x xs => exact ⟨x, xs, rfl⟩
  obtain ⟨r, rr, ⟨rfl, N, mN, hN⟩ | ⟨P, rfl, hP, lP, sP⟩⟩ := msplit_negsO (den := den) ob a (N₀ :: negs₀) lits []
  · exact absurd (hN w₀) (hn₀ N mN)
  simp only [List.append_nil] at rr
  have rr' := rr; simp only [Term.list] at rr'
  have hPr : ∀ p ∈ P, MRestLit B den p := fun p mp => by
    obtain ⟨-, f, k, ntag, nl, rfl, -, snl, -, rest⟩ := hP p mp
    exact ⟨f, k, ntag, nl, rfl, snl, rest⟩
  obtain ⟨full, acc', rfull, hrun, hacc, sacc⟩ := mproj_valueL ob mz mono inB (fun i hi => ops [] i hi) resp hn P
    (fun p mp => (hP p mp).1) hPr (fieldsV_eraseKey (a := a) sl) hb rest ⟨_, split₀.2⟩ hf ha (j := j)
    (by rw [lP]; omega)
  refine ⟨k, P, acc', ?_, fv_lvl mono (by rw [lP]; omega) hacc, lP, fun o => ?_, hf, hb, rest, hP, sP⟩
  · rcases hrun with ⟨eq, rfl⟩ | ⟨ne, s, rk, ⟨rfl, rfl⟩ | ⟨rfl, Q, rQ, rf⟩⟩
    · cases P with
      | nil => simp [Elixir.Module.Types.Descr.«map_split_key_line/5», run,
          Elixir.Module.Types.Descr.«map_split_negative_pairs_key/2», rr', rfull, Erlang.erlang.«==/2», eq, Term.list]
      | cons p P => simp [Elixir.Module.Types.Descr.«map_split_key_line/5», run,
          Elixir.Module.Types.Descr.«map_split_negative_pairs_key/2», rr', rfull, Erlang.erlang.«==/2», eq, Term.list]
    · cases P with
      | nil => simp [Elixir.Module.Types.Descr.«map_split_key_line/5», run,
          Elixir.Module.Types.Descr.«map_split_negative_pairs_key/2», rr', rfull, Erlang.erlang.«==/2», ne, rk,
          Lynx.Term.isMember, boolAtom, Term.list, Erlang.erlang.«/=/2», Lynx.Except.andAlso]
      | cons p P => simp [Elixir.Module.Types.Descr.«map_split_key_line/5», run,
          Elixir.Module.Types.Descr.«map_split_negative_pairs_key/2», rr', rfull, Erlang.erlang.«==/2», ne, rk,
          Lynx.Term.isMember, boolAtom, Term.list, Erlang.erlang.«/=/2», Lynx.Except.andAlso]
    · cases P with
      | nil => simp [Elixir.Module.Types.Descr.«map_split_key_line/5», run,
          Elixir.Module.Types.Descr.«map_split_negative_pairs_key/2», rr', rfull, Erlang.erlang.«==/2», ne, rk, rQ, rf,
          Lynx.Term.isMember, boolAtom, Term.list, Erlang.erlang.«/=/2», Lynx.Except.andAlso]
      | cons p P => simp [Elixir.Module.Types.Descr.«map_split_key_line/5», run,
          Elixir.Module.Types.Descr.«map_split_negative_pairs_key/2», rr', rfull, Erlang.erlang.«==/2», ne, rk, rQ, rf,
          Lynx.Term.isMember, boolAtom, Term.list, Erlang.erlang.«/=/2», Lynx.Except.andAlso]
  · rw [sacc]
    refine or_congr Iff.rfl ⟨fun ⟨w', hf', hr', out⟩ => long_of_restO ob a g hP sP hf' ((rest w').mp hr') out, ?_⟩
    rintro ⟨w, hw, rfl⟩
    obtain ⟨hmw, hnw⟩ := inMLine_iff.mp hw
    obtain ⟨hfw, hrw⟩ := (msem_atO ob g l a w).mp hmw
    exact ⟨eraseK a w, hfw, (rest _).mpr hrw, fun p mp hp => by
      obtain ⟨N, mN, hN⟩ := (sP w).mpr ⟨p, mp, hp⟩
      exact hnw N mN hN⟩
/-- One line of the general clause of `map_update_named_key/5` with a constant: the pairs of the line's maps whose
key holds a value, as maps with the key removed, and with `:keep`, of those without the key. -/
theorem updk_line_pairs {n : Nat} (hn : K + 4 ≤ n) (a : String) {v : Term} (hv : B v)
    (vne : ∃ x, den v x) (keep : Bool) {tag : Term} {l : List (Term × Term)} {negs : List Term} (g : TagV B tag)
    (sl : FieldsV B l) (lits : ∀ N ∈ negs, MapLitV B N)
    (ne : ∃ w, InMLine den (.tuple #[tag, fieldsTerm l, Term.list negs]) w) {acc : Term} {j : Nat}
    (ha : FieldValue (F j) acc) (hj : j + lineCost (.tuple #[tag, fieldsTerm l, Term.list negs]) ≤ M) :
    ∃ (k : Int) (P : List Term) (acc' : Term) (Q : List Term),
      Elixir.Module.Types.Descr.«map_split_key_line/5» (D (n + 2)) tag (fieldsTerm l) (Term.list negs) (.atom a) acc =
        .ok (.tuple #[acc', fieldAt tag l a, .tuple #[.integer k, tag, fieldsTerm (eraseKey a l)], Term.list P]) ∧
      Elixir.Module.Types.Descr.«map_update_prepare_pairs/4» (D (n + 2)) (Term.list P) (fieldAt tag l a)
        (.tuple #[.integer k, tag, fieldsTerm (eraseKey a l)])
        (.tuple #[.tuple #[.atom "constant", .tuple #[v, .atom "false"]], modeT keep]) = .ok (Term.list Q) ∧
      FieldValue (F (j + lineCost (.tuple #[tag, fieldsTerm l, Term.list negs]))) acc' ∧
      (∀ o, FieldSem den acc' o ↔ FieldSem den acc o ∨ LongM den (.tuple #[tag, fieldsTerm l, Term.list negs]) a o) ∧
      UpdQ B a (.tuple #[v, .atom "false"]) keep Q ∧
      (∀ w, WithF B den (.tuple #[v, .atom "false"]) Q (eraseK a w) ↔
        ∃ x, InMLine den (.tuple #[tag, fieldsTerm l, Term.list negs]) (setK a (some x) w)) ∧
      (∀ w, WithF B den absF Q (eraseK a w) ↔
        keep = Bool.true ∧ InMLine den (.tuple #[tag, fieldsTerm l, Term.list negs]) (setK a none w)) ∧
      Q.length ≤ 2 * lineCost (.tuple #[tag, fieldsTerm l, Term.list negs]) := by
  obtain ⟨k, P, acc', run, hacc, lP, sacc, hf, hb, rest, hP, sP⟩ := updk_split_line ob mz obT mono inB subB sub ops cv
    resp hn a g sl lits ne ha hj
  obtain ⟨w₀, hw₀⟩ := ne
  have nr : ∃ w, denMF B den (.tuple #[.integer k, tag, fieldsTerm (eraseKey a l)]) w = Bool.true :=
    ⟨_, (rest _).mpr ((msem_atO ob g l a w₀).mp (inMLine_iff.mp hw₀).1).2⟩
  have orest := oField_litA hb (a := a) (by simp [lookup_eraseKey])
  obtain ⟨t, o, ef', ht⟩ := hf
  obtain ⟨Q, rQ, uQ, sN, sA, lQ⟩ := updk_project5 ob mz hn a P hP ht hb orest nr hv vne keep
  have line : ∀ w o', InMLine den (.tuple #[tag, fieldsTerm l, Term.list negs]) (setK a o' w) ↔
      FieldSem den (.tuple #[t, boolAtom o]) o' ∧
        denMF B den (.tuple #[.integer k, tag, fieldsTerm (eraseKey a l)]) (eraseK a w) = Bool.true ∧
        ∀ p ∈ P, ¬MPairIn B den p o' (eraseK a w) := by
    intro w o'
    rw [inMLine_iff, msem_atO ob g l a, ← ef', rest, eraseK_setK, and_assoc]
    simp only [setK, ite_true]
    refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h p mp hp => ?_, fun h N mN hN => ?_⟩)
    · obtain ⟨N, mN, hN⟩ := (sP (setK a o' w)).mpr ⟨p, mp, by simpa [setK, eraseK_setK] using hp⟩
      exact h N mN (by simpa [setK] using hN)
    · obtain ⟨p, mp, hp⟩ := (sP (setK a o' w)).mp (by simpa [setK] using ⟨N, mN, hN⟩)
      exact h p mp (by simpa [setK, eraseK_setK] using hp)
  refine ⟨k, P, acc', Q, run, ?_, hacc, sacc, uQ, fun w => ?_, fun w => ?_, ?_⟩
  rotate_left 3
  · rw [lineCost_eq, ← lP]; omega
  · rw [ef']
    cases keep
    · simpa [Elixir.Module.Types.Descr.«map_update_prepare_pairs/4», modeT, boolAtom] using rQ
    · simpa [Elixir.Module.Types.Descr.«map_update_prepare_pairs/4», modeT, boolAtom] using rQ
  · rw [sN]
    refine ⟨fun ⟨x, hx, hr, out⟩ => ⟨x, (line w (some x)).mpr ⟨?_, hr, out⟩⟩, fun ⟨x, hx⟩ => ?_⟩
    · rw [fieldSem_mk]; exact Or.inr ⟨x, rfl, hx⟩
    · obtain ⟨hf', hr, out⟩ := (line w (some x)).mp hx
      rw [fieldSem_mk] at hf'
      rcases hf' with ⟨h, -⟩ | ⟨x', e, hx'⟩
      · cases h
      · cases e; exact ⟨x, hx', hr, out⟩
  · rw [sA, line, fieldSem_mk]
    constructor
    · rintro ⟨hk, ho, hr, out⟩; exact ⟨hk, Or.inl ⟨rfl, ho⟩, hr, out⟩
    · rintro ⟨hk, ⟨-, ho⟩ | ⟨x, e, -⟩, hr, out⟩
      · exact ⟨hk, ho, hr, out⟩
      · cases e


/-- The line fold of the general clause of `map_update_named_key/5`: the old field climbs `fcost` levels, and the pairs
are at most twice as many. -/
theorem updk_keep_fold {n : Nat} (hn : K + 4 ≤ n) (a : String) {v : Term} (hv : B v)
    (vne : ∃ x, den v x) (keep : Bool) (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w)
    (hc : fcost lines ≤ M) :
    ∃ (pr : List Term) (Fo : Term), Erlang.lists.«foldl/3» (D (n + 3))
        (.function false "Elixir.Module.Types.Descr" "-map_update_named_key/5-fun-0-" 2
          #[.atom a, .tuple #[.tuple #[.atom "constant", .tuple #[v, .atom "false"]], modeT keep]])
        (.tuple #[.nil, .tuple #[.map [], .atom "false"]]) (Term.list lines) = .ok (.tuple #[Term.list pr, Fo]) ∧
      FieldValue (F (fcost lines)) Fo ∧ (∀ o, FieldSem den Fo o ↔ ∃ L ∈ lines, LongM den L a o) ∧
      UpdQ B a (.tuple #[v, .atom "false"]) keep pr ∧
      (∀ w, WithF B den (.tuple #[v, .atom "false"]) pr (eraseK a w) ↔
        ∃ L ∈ lines, ∃ x, InMLine den L (setK a (some x) w)) ∧
      (∀ w, WithF B den absF pr (eraseK a w) ↔ keep = Bool.true ∧ ∃ L ∈ lines, InMLine den L (setK a none w)) ∧
      pr.length ≤ 2 * fcost lines := by
  obtain ⟨r, ⟨pr, Fo, rfl, hF, sF, uQ, sN, sA, lpr⟩, run⟩ := foldl_rel_atB (m := n + 3) "Elixir.Module.Types.Descr"
    "-map_update_named_key/5-fun-0-" #[.atom a, .tuple #[.tuple #[.atom "constant", .tuple #[v, .atom "false"]], modeT keep]]
    (fun pre r => ∃ (pr : List Term) (Fo : Term), r = .tuple #[Term.list pr, Fo] ∧
      FieldValue (F (fcost pre)) Fo ∧ (∀ o, FieldSem den Fo o ↔ ∃ L ∈ pre, LongM den L a o) ∧
      UpdQ B a (.tuple #[v, .atom "false"]) keep pr ∧
      (∀ w, WithF B den (.tuple #[v, .atom "false"]) pr (eraseK a w) ↔
        ∃ L ∈ pre, ∃ x, InMLine den L (setK a (some x) w)) ∧
      (∀ w, WithF B den absF pr (eraseK a w) ↔ keep = Bool.true ∧ ∃ L ∈ pre, InMLine den L (setK a none w)) ∧
      pr.length ≤ 2 * fcost pre) lines
    (fun pre L r ⟨rst, ex⟩ ⟨pr, Fo, er, hF, sF, uQ, sN, sA, lpr⟩ => by
      subst er
      have mL : L ∈ lines := by rw [← ex]; simp
      have cost : fcost pre + lineCost L + fcost rst = fcost lines := by
        rw [← ex, fcost_append, fcost_cons]; omega
      have cpre : fcost (pre ++ [L]) = fcost pre + lineCost L := by
        rw [fcost_append, fcost_cons, show fcost [] = 0 from rfl, Nat.add_zero]
      obtain ⟨⟨tag, l, negs, rfl, g, sl, lits⟩, ne⟩ := hl _ mL
      obtain ⟨k, P, acc', Q, rs, rp, hacc, sacc, uQ', sN', sA', lQ⟩ := updk_line_pairs ob mz obT mono inB subB sub ops cv
        resp hn a hv vne keep g sl lits ne hF (by omega)
      refine ⟨_, ⟨Q.reverse ++ pr, acc', rfl, by rw [cpre]; exact hacc, fun o => ?_, fun q mq => ?_, fun w => ?_,
        fun w => ?_, by simp only [List.length_append, List.length_reverse, cpre]; omega⟩, ?_⟩
      · rw [sacc, sF]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro (⟨L', mL', h⟩ | h)
          · exact ⟨L', Or.inl mL', h⟩
          · exact ⟨_, Or.inr rfl, h⟩
        · rintro ⟨L', mL' | rfl, h⟩
          · exact Or.inl ⟨L', mL', h⟩
          · exact Or.inr h
      · rcases List.mem_append.mp mq with mq | mq
        · exact uQ' q (List.mem_reverse.mp mq)
        · exact uQ q mq
      · have : WithF B den (.tuple #[v, .atom "false"]) (Q.reverse ++ pr) (eraseK a w) ↔
            WithF B den (.tuple #[v, .atom "false"]) Q (eraseK a w) ∨
              WithF B den (.tuple #[v, .atom "false"]) pr (eraseK a w) := by
          rw [withF_append]; simp [WithF]
        rw [this, sN', sN]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro (h | ⟨L', mL', h⟩)
          · exact ⟨_, Or.inr rfl, h⟩
          · exact ⟨L', Or.inl mL', h⟩
        · rintro ⟨L', mL' | rfl, h⟩
          · exact Or.inr ⟨L', mL', h⟩
          · exact Or.inl h
      · have : WithF B den absF (Q.reverse ++ pr) (eraseK a w) ↔
            WithF B den absF Q (eraseK a w) ∨ WithF B den absF pr (eraseK a w) := by
          rw [withF_append]; simp [WithF]
        rw [this, sA', sA]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro (⟨hk, h⟩ | ⟨hk, L', mL', h⟩)
          · exact ⟨hk, _, Or.inr rfl, h⟩
          · exact ⟨hk, L', Or.inl mL', h⟩
        · rintro ⟨hk, L', mL' | rfl, h⟩
          · exact Or.inr ⟨hk, L', mL', h⟩
          · exact Or.inl ⟨hk, h⟩
      · rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_named_key/5-fun-0-/2».pure]
        simp [Elixir.Module.Types.Descr.«-map_update_named_key/5-fun-0-/4», rs, rp, USort.rev2])
    (.tuple #[.nil, .tuple #[.map [], .atom "false"]])
    ⟨[], _, rfl, (let ⟨t, o, e, ht⟩ := (none_fieldO (den := den) ob).1; ⟨t, o, e, inB ht⟩ : FieldValue (F 0) _),
      fun o => by simp [(none_fieldO (den := den) ob).2 o], by simp [UpdQ],
      fun w => by simp [withF_nil], fun w => by simp [withF_nil], by simp⟩
  exact ⟨pr, Fo, run, hF, sF, uQ, sN, sA, lpr⟩


/-- Uniting rests over `B` without a key over the levels and putting a field there: the maps the field accepts whose
other keys are those of one of the rests, a map field of the level of the number of rests when the leaf puts keep it. -/
theorem updk_put_rests {m : Nat} (hm : K + 2 ≤ m) (a : String) {v ov : Term} {P : MW V → Prop}
    (lp : LeafPut Ty den a v ov P) {J : Nat}
    (leafC : ∀ {lit}, MLit (F J) lit → Lacks a lit → ∃ lit',
      Elixir.Module.Types.Descr.«map_put_key_leaf/4» lit (.atom a) v ov = .ok lit' ∧ MLit (F J) lit' ∧ IsLeaf lit')
    (topC : ∀ k : Int, ∃ lit', Elixir.Module.Types.Descr.«map_put_key_leaf/4» (.tuple #[.integer k, .atom "open", .nil])
      (.atom a) v ov = .ok lit' ∧ MLit (F J) lit' ∧ IsLeaf lit')
    (rs : List Term) (hrs : ∀ b ∈ rs, MField B b ∧ OField (LitA B a) b) (hJ : rs.length ≤ J) (hJM : J ≤ M) :
    ∃ r', (do
        let u ← Elixir.Module.Types.Descr.«map_union_all/1» (D m) (Term.list rs)
        Elixir.Module.Types.Descr.«map_put_key_bdd/5» u (.atom a) v ov (.atom "false")) = .ok r' ∧
      MField (F J) r' ∧ MField Ty r' ∧
      ∀ w, denMF Ty den r' w = Bool.true ↔ P w ∧ ∃ b ∈ rs, denMF B den b (eraseK a w) = Bool.true := by
  obtain ⟨r, rr, fr, kr, sr⟩ := munion_allL obT mono sub ops (m := m) hm (mergeOk_litA a) rs.length 0 rs
    (Nat.le_refl _) (by omega) fun b mb => by
      obtain ⟨fb, ob'⟩ := hrs b mb
      exact ⟨OField.mono (ok := MLit B) (fun _ h => MLit.mono (E := B) (E' := F 0) (fun _ h => inB h) h) fb,
        OField.mono (ok := LitA B a) (fun _ h => ⟨MLit.mono (E := B) (E' := Ty) (fun _ h => subB h) h.1, h.2⟩) ob'⟩
  have sr' : ∀ w, denMF Ty den r w = Bool.true ↔ ∃ b ∈ rs, denMF B den b w = Bool.true := fun w => by
    rw [sr]
    exact ⟨fun ⟨b, mb, h⟩ => ⟨b, mb, by rw [cv (hrs b mb).1]; exact h⟩,
      fun ⟨b, mb, h⟩ => ⟨b, mb, by rw [← cv (hrs b mb).1]; exact h⟩⟩
  rcases kr with ⟨k, rfl⟩ | wr
  · obtain ⟨lit', run, ml', il', sem⟩ := lp.top k
    obtain ⟨lit'', run', ml'', -⟩ := topC k
    rw [run] at run'
    cases run'
    obtain ⟨k', x, y, rfl⟩ := il'
    refine ⟨_, ?_, Or.inr (Bdd.leaf_iff.mpr ml''), Or.inr (Bdd.leaf_iff.mpr ml'), fun w => ?_⟩
    · simp [rr, Elixir.Module.Types.Descr.«map_put_key_bdd/5», run]
    · have top := (sr' (eraseK a w)).mp (by simp [denMF_top])
      rw [denMF_bdd (Bdd.leaf_iff.mpr ml'), eval_leaf, sem, bp_true]
      exact ⟨fun h => ⟨h, top⟩, fun h => h.1⟩
  obtain ⟨r', run, wr', sem⟩ := put_bdd a lp _ r wr (fun _ h => h) Bool.false
  have wF : Bdd (MLit (F rs.length)) r := by
    rcases fr with ⟨k, rfl⟩ | wf
    · exact absurd ⟨_, rfl⟩ (Bdd.leaf_iff.mp wr).1.2.1
    · simpa using wf
  obtain ⟨r'', run', wr''⟩ := updk_put_bdd_cls a leafC topC _ r (Bdd.and wF wr)
    (fun t ⟨h₁, h₂⟩ => ⟨MLit.mono (fun _ h => lvl_le mono hJ h) h₁, h₂.2⟩) Bool.false
  rw [run] at run'
  cases run'
  have wr₀ : Bdd (MLit Ty) r := wr.mono fun _ h => h.1
  refine ⟨r', ?_, Or.inr wr'', Or.inr wr', fun w => ?_⟩
  · simpa [rr] using run
  · rw [denMF_bdd wr', ← sr', denMF_bdd wr₀]
    by_cases hp : P w
    · rw [(sem w).1 hp]; simp [hp]
    · rw [(sem w).2 rfl hp]; simp [hp]

/-- The puts of `map_update_named_key/5` over groups of rests: the new field into the rests of present keys, and the
absent field into the rests of absent ones, map fields of the level of the number of pairs. -/
theorem updk_group_bdds {m : Nat} (hm : K + 2 ≤ m) (a : String) {v : Term} (hv : B v)
    {keep : Bool} (pairs : List Term) (hp : UpdQ B a (.tuple #[v, .atom "false"]) keep pairs)
    (entries : List (Term × Term)) (inv : GInv v pairs entries)
    (len : ∀ e ∈ entries, ∀ rs, e.2 = Term.list rs → rs.length ≤ pairs.length) {J : Nat} (hJ : pairs.length ≤ J)
    (hJM : J ≤ M) :
    ∃ bdds, Erlang.lists.«map/2» (D (m + 1)) (.function false "Elixir.Module.Types.Descr" "-map_update_named_key/5-fun-2-" 1
        #[.atom a]) (Term.list ((mapEntries entries).map fun e => .tuple #[e.1, e.2])) = .ok (Term.list bdds) ∧
      bdds.length = (mapEntries entries).length ∧
      (∀ b ∈ bdds, MField (F J) b ∧ MField Ty b) ∧
      ∀ w, (∃ b ∈ bdds, denMF Ty den b w = Bool.true) ↔
        (PutAt den v a w ∧ WithF B den (.tuple #[v, .atom "false"]) pairs (eraseK a w)) ∨
        (w (.atom a) = none ∧ WithF B den absF pairs (eraseK a w)) := by
  classical
  have hN : F J (.map []) := lvl_le mono (Nat.zero_le _) (inB ob.none)
  have hvJ : F J v := lvl_le mono (Nat.zero_le _) (inB hv)
  have each : ∀ x ∈ (mapEntries entries).map (fun e => Term.tuple #[e.1, e.2]), ∃ r,
      (D (m + 1)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_named_key/5-fun-2-" 1 #[.atom a]) #[x] =
        .ok r ∧ (MField (F J) r ∧ MField Ty r) ∧ ∃ e ∈ mapEntries entries, x = .tuple #[e.1, e.2] ∧ ∃ rs,
          e.2 = Term.list rs ∧
          ∀ w, denMF Ty den r w = Bool.true ↔
            ((e.1 = .tuple #[v, .atom "false"] ∧ PutAt den v a w) ∨ (e.1 = absF ∧ w (.atom a) = none)) ∧
            ∃ b ∈ rs, denMF B den b (eraseK a w) = Bool.true := by
    intro x mx
    obtain ⟨e, me, rfl⟩ := List.mem_map.mp mx
    obtain ⟨ke, rs, hv', hb⟩ := (inv.1 e (mem_of_mem_mapEntries me))
    have lrs := len e (mem_of_mem_mapEntries me) rs hv'
    have hrs : ∀ b ∈ rs, MField B b ∧ OField (LitA B a) b := fun b mb => by
      obtain ⟨f, b', eq, -, fb, ob'⟩ := hp _ (hb b mb)
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at eq
      obtain ⟨-, rfl⟩ := eq
      exact ⟨fb, ob'⟩
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_named_key/5-fun-2-/1».pure]
    rcases ke with ke | ke
    · obtain ⟨r, rr, fr, fr', sr⟩ := updk_put_rests ob mz obT mono inB subB sub ops cv resp hm a
        (leafPut_putO obT a (subB hv)) (J := J) (fun hl la => updk_put_leaf obT sub a hvJ hl la)
        (fun k => updk_put_top obT sub a hvJ k) rs hrs (by omega) hJM
      refine ⟨r, ?_, ⟨fr, fr'⟩, e, me, rfl, rs, hv', fun w => ?_⟩
      · rw [ke, hv']; simpa [Elixir.Module.Types.Descr.«-map_update_named_key/5-fun-2-/2»] using rr
      · rw [sr]
        exact ⟨fun ⟨h₁, h₂⟩ => ⟨Or.inl ⟨ke, h₁⟩, h₂⟩, fun ⟨h₁, h₂⟩ => ⟨h₁.elim (·.2) fun ⟨h, _⟩ =>
          absurd (ke.symm.trans h) new_ne_absF, h₂⟩⟩
    · obtain ⟨r, rr, fr, fr', sr⟩ := updk_put_rests ob mz obT mono inB subB sub ops cv resp hm a
        (leafPut_delO obT a) (J := J) (fun hl la => updk_del_leaf obT sub hN a hl la)
        (fun k => updk_del_top obT sub hN a k) rs hrs (by omega) hJM
      refine ⟨r, ?_, ⟨fr, fr'⟩, e, me, rfl, rs, hv', fun w => ?_⟩
      · rw [ke, hv']; simpa [Elixir.Module.Types.Descr.«-map_update_named_key/5-fun-2-/2», absF] using rr
      · rw [sr]
        exact ⟨fun ⟨h₁, h₂⟩ => ⟨Or.inr ⟨ke, h₁⟩, h₂⟩, fun ⟨h₁, h₂⟩ => ⟨h₁.elim (fun ⟨h, _⟩ =>
          absurd (h.symm.trans ke) new_ne_absF) (·.2), h₂⟩⟩
  let g : Term → Term := fun x => if hx : x ∈ (mapEntries entries).map (fun e => Term.tuple #[e.1, e.2]) then
    Classical.choose (each x hx) else .nil
  have hg : ∀ x ∈ (mapEntries entries).map (fun e => Term.tuple #[e.1, e.2]),
      (D (m + 1)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_named_key/5-fun-2-" 1 #[.atom a]) #[x] =
        .ok (g x) ∧ (MField (F J) (g x) ∧ MField Ty (g x)) ∧ ∃ e ∈ mapEntries entries, x = .tuple #[e.1, e.2] ∧ ∃ rs,
          e.2 = Term.list rs ∧
          ∀ w, denMF Ty den (g x) w = Bool.true ↔
            ((e.1 = .tuple #[v, .atom "false"] ∧ PutAt den v a w) ∨ (e.1 = absF ∧ w (.atom a) = none)) ∧
            ∃ b ∈ rs, denMF B den b (eraseK a w) = Bool.true := fun x hx => by
    simp only [g, dite_eq_left hx]
    exact Classical.choose_spec (each x hx)
  refine ⟨((mapEntries entries).map fun e => Term.tuple #[e.1, e.2]).map g,
    map_list _ _ _ _ g _ fun x hx => (hg x hx).1, by simp, fun b mb => ?_, fun w => ?_⟩
  · obtain ⟨x, mx, rfl⟩ := List.mem_map.mp mb
    exact (hg x mx).2.1
  -- The rests of a field, found among the enumerated bindings.
  have find : ∀ f b', UKey v f → Term.tuple #[f, b'] ∈ pairs → ∃ x ∈ (mapEntries entries).map
      (fun e => Term.tuple #[e.1, e.2]), ∃ rs, x = .tuple #[f, Term.list rs] ∧ b' ∈ rs := by
    intro f b' kf mb
    obtain ⟨rs, hl, mr⟩ := inv.2 f b' mb
    rw [← mapLookup_mapEntries] at hl
    simp only [mapLookup, Option.map_eq_some_iff, equalExact_eq_decide] at hl
    obtain ⟨e, he, ee⟩ := hl
    have me := List.mem_of_find?_eq_some he
    have ce : compareExact (fuel f e.1) f e.1 = .eq := by simpa using List.find?_some he
    have : e.1 = f := Classical.byContradiction fun ne =>
      keyed_apart (inv.1 e (mem_of_mem_mapEntries me)).1 kf ne ce
    exact ⟨_, List.mem_map.mpr ⟨e, me, rfl⟩, rs, by rw [this, ee], mr⟩
  have unlist : ∀ {xs ys : List Term}, Term.list xs = Term.list ys → xs = ys := fun h => by
    have := congrArg Term.properList? h
    simpa [Term.properList?_list] using this
  constructor
  · rintro ⟨b, mb, hb⟩
    obtain ⟨x, mx, rfl⟩ := List.mem_map.mp mb
    obtain ⟨-, -, e, me, rfl, rs, hrs, sem⟩ := hg x mx
    obtain ⟨⟨h₁, h₁'⟩ | ⟨h₁, h₁'⟩, b', mb', hb'⟩ := (sem w).mp hb
    all_goals
      obtain ⟨-, rs', hrs', inp⟩ := inv.1 e (mem_of_mem_mapEntries me)
      rw [hrs] at hrs'
      obtain rfl := unlist hrs'
    · exact Or.inl ⟨h₁', b', by rw [← h₁]; exact inp b' mb', hb'⟩
    · exact Or.inr ⟨h₁', b', by rw [← h₁]; exact inp b' mb', hb'⟩
  · have back : ∀ f b', UKey v f → Term.tuple #[f, b'] ∈ pairs → denMF B den b' (eraseK a w) = Bool.true →
        ((f = .tuple #[v, .atom "false"] ∧ PutAt den v a w) ∨ (f = absF ∧ w (.atom a) = none)) →
        ∃ b ∈ ((mapEntries entries).map fun e => Term.tuple #[e.1, e.2]).map g, denMF Ty den b w = Bool.true := by
      intro f b' kf mb' hb' hf
      obtain ⟨x, mx, rs, rfl, mr⟩ := find f b' kf mb'
      obtain ⟨-, -, e, me, ex, rs', hrs, sem⟩ := hg _ mx
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at ex
      obtain ⟨e₁, e₂⟩ := ex
      rw [← e₂] at hrs
      obtain rfl := unlist hrs
      refine ⟨_, List.mem_map.mpr ⟨_, mx, rfl⟩, (sem w).mpr ⟨?_, b', mr, hb'⟩⟩
      rw [← e₁]; exact hf
    rintro (⟨hp', b', mb', hb'⟩ | ⟨hn, b', mb', hb'⟩)
    · exact back _ b' (Or.inl rfl) mb' hb' (Or.inl ⟨rfl, hp'⟩)
    · exact back _ b' (Or.inr rfl) mb' hb' (Or.inr ⟨rfl, hn⟩)

omit ob mz obT mono inB subB sub ops cv resp in
/-- Distinct enumerated bindings of the update fields: at most two. -/
theorem updk_ukeys_le_two {v : Term} {entries : List (Term × Term)} (h : ∀ e ∈ entries, UKey v e.1) :
    (mapEntries entries).length ≤ 2 := by
  have dist := mapEntries_distinct entries
  have hk : ∀ e ∈ mapEntries entries, UKey v e.1 := fun e me => h e (mem_of_mem_mapEntries me)
  generalize mapEntries entries = es at dist hk
  match es, dist, hk with
  | [], _, _ => simp
  | [_], _, _ => simp
  | [_, _], _, _ => simp
  | e₁ :: e₂ :: e₃ :: rest, dist, hk =>
    exfalso
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at dist
    have k₁ := hk e₁ (by simp)
    have k₂ := hk e₂ (by simp)
    have k₃ := hk e₃ (by simp)
    rcases k₁ with h₁ | h₁ <;> rcases k₂ with h₂ | h₂ <;> rcases k₃ with h₃ | h₃
    all_goals first
      | exact dist.1.1 (by rw [h₁, h₂]; exact compareExact_self _)
      | exact dist.1.2.1 (by rw [h₁, h₃]; exact compareExact_self _)
      | exact dist.2.1.1 (by rw [h₂, h₃]; exact compareExact_self _)

/-- The end of the general clause of `map_update_named_key/5`: grouping the pairs by field and putting each field. -/
theorem updk_keep_tail {m : Nat} (hm : K + 2 ≤ m) (a : String) {v : Term} (hv : B v) (keep : Bool)
    (pairs : List Term) (hp : UpdQ B a (.tuple #[v, .atom "false"]) keep pairs) {J : Nat} (hJ : pairs.length ≤ J)
    (hJM : J ≤ M) :
    ∃ bdds, (∀ κ : Term → Except Exception Term, (do
        let p ← Elixir.Module.Types.Descr.«map_update_maybe_apply_callback/2» (D (m + 1)) (Term.list pairs)
          (.tuple #[.tuple #[.atom "constant", .tuple #[v, .atom "false"]], modeT keep])
        let groups ← Erlang.lists.«foldl/3» (D (m + 1))
          (.function false "Elixir.Module.Types.Descr" "-map_update_named_key/5-fun-1-" 2 #[]) (.map []) p
        let l ← Erlang.maps.«to_list/1» groups
        let b ← Erlang.lists.«map/2» (D (m + 1)) (.function false "Elixir.Module.Types.Descr" "-map_update_named_key/5-fun-2-" 1
          #[.atom a]) l
        κ b) = κ (Term.list bdds)) ∧ bdds.length ≤ 2 ∧
      (∀ b ∈ bdds, MField (F J) b ∧ MField Ty b) ∧
      ∀ w, (∃ b ∈ bdds, denMF Ty den b w = Bool.true) ↔
        (PutAt den v a w ∧ WithF B den (.tuple #[v, .atom "false"]) pairs (eraseK a w)) ∨
        (w (.atom a) = none ∧ WithF B den absF pairs (eraseK a w)) := by
  have hk : ∀ q ∈ pairs, ∃ f b, q = .tuple #[f, b] ∧ UKey v f := fun q mq => by
    obtain ⟨f, b, rfl, hf, -⟩ := hp q mq
    exact ⟨f, b, rfl, hf.elim Or.inl fun h => Or.inr h.2⟩
  obtain ⟨entries, rg, inv, len⟩ := updk_group_fold (m + 1) pairs hk
  obtain ⟨bdds, rb, lb, fb, sb⟩ := updk_group_bdds ob mz obT mono inB subB sub ops cv resp hm a hv pairs hp entries inv
    len hJ hJM
  refine ⟨bdds, fun κ => ?_, by rw [lb]; exact updk_ukeys_le_two fun e me => (inv.1 e me).1, fb, sb⟩
  simp [Elixir.Module.Types.Descr.«map_update_maybe_apply_callback/2», rg, Erlang.maps.«to_list/1», rb]


/-- The general clause of `map_update_named_key/5` with a constant, for `:keep` and `:reject`: the maps of the lines
whose key holds a value, with the key set to a value of the type, and with `:keep`, those without the key; at most two
map fields of the level twice the cost of the lines, and the old field `fcost` levels up. -/
theorem updk_keep_lines {n : Nat} (hn : K + 4 ≤ n) (a : String) {v : Term} (hv : B v)
    (vne : ∃ x, den v x) (keep : Bool) (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w)
    (ow : Term) (hc : 2 * fcost lines ≤ M) :
    ∃ (bdds : List Term) (Fo : Term), Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 3)) (Term.list lines)
        (.atom a) (.tuple #[.tuple #[.atom "constant", .tuple #[v, .atom "false"]], modeT keep]) (.atom "true") ow =
        .ok (.tuple #[Term.list bdds, Fo]) ∧ bdds.length ≤ 2 ∧
      (∀ b ∈ bdds, MField (F (2 * fcost lines)) b ∧ MField Ty b) ∧
      FieldValue (F (fcost lines)) Fo ∧ (∀ o, FieldSem den Fo o ↔ ∃ L ∈ lines, LongM den L a o) ∧
      ∀ w, (∃ b ∈ bdds, denMF Ty den b w = Bool.true) ↔
        (PutAt den v a w ∧ ∃ L ∈ lines, ∃ x, InMLine den L (setK a (some x) w)) ∨
        (keep = Bool.true ∧ w (.atom a) = none ∧ ∃ L ∈ lines, InMLine den L w) := by
  have fvB : ∀ {f} (j : Nat), FieldValue B f → FieldValue (F j) f := fun j h =>
    let ⟨t, o, e, ht⟩ := h; ⟨t, o, e, lvl_le mono (Nat.zero_le _) (inB ht)⟩
  unfold Elixir.Module.Types.Descr.«map_update_named_key/5»
  simp only [modeT]
  split
  · rename_i h; simp at h
  · rename_i h _; cases keep <;> simp at h
  rotate_left
  · rename_i h₁ h₂ _; exact absurd rfl h₂
  -- Both paths give the pairs of the lines and their old field.
  have tail : ∀ (pairs : List Term), UpdQ B a (.tuple #[v, .atom "false"]) keep pairs →
      pairs.length ≤ 2 * fcost lines →
      (∀ w, WithF B den (.tuple #[v, .atom "false"]) pairs (eraseK a w) ↔
        ∃ L ∈ lines, ∃ x, InMLine den L (setK a (some x) w)) →
      (∀ w, WithF B den absF pairs (eraseK a w) ↔ keep = Bool.true ∧ ∃ L ∈ lines, InMLine den L (setK a none w)) →
      ∃ bdds, (∀ κ : Term → Except Exception Term, (do
        let p ← Elixir.Module.Types.Descr.«map_update_maybe_apply_callback/2» (D (n + 3)) (Term.list pairs)
          (.tuple #[.tuple #[.atom "constant", .tuple #[v, .atom "false"]], modeT keep])
        let groups ← Erlang.lists.«foldl/3» (D (n + 3))
          (.function false "Elixir.Module.Types.Descr" "-map_update_named_key/5-fun-1-" 2 #[]) (.map []) p
        let l ← Erlang.maps.«to_list/1» groups
        let b ← Erlang.lists.«map/2» (D (n + 3)) (.function false "Elixir.Module.Types.Descr" "-map_update_named_key/5-fun-2-" 1
          #[.atom a]) l
        κ b) = κ (Term.list bdds)) ∧ bdds.length ≤ 2 ∧ (∀ b ∈ bdds, MField (F (2 * fcost lines)) b ∧ MField Ty b) ∧
      ∀ w, (∃ b ∈ bdds, denMF Ty den b w = Bool.true) ↔
        (PutAt den v a w ∧ ∃ L ∈ lines, ∃ x, InMLine den L (setK a (some x) w)) ∨
        (keep = Bool.true ∧ w (.atom a) = none ∧ ∃ L ∈ lines, InMLine den L w) := by
    intro pairs hp lp sN sA
    obtain ⟨bdds, rb, lb, fb, sb⟩ := updk_keep_tail ob mz obT mono inB subB sub ops cv resp (m := n + 2) (by omega) a hv
      keep pairs hp lp hc
    refine ⟨bdds, rb, lb, fb, fun w => (sb w).trans ?_⟩
    rw [sN]
    refine or_congr Iff.rfl ⟨fun ⟨hn, h⟩ => ?_, fun ⟨hk, hn, h⟩ => ⟨hn, (sA w).mpr ⟨hk, ?_⟩⟩⟩
    · obtain ⟨hk, L, mL, hL⟩ := (sA w).mp h
      have e : setK a none w = w := by funext κ; by_cases h' : κ = .atom a <;> simp [setK, h', hn]
      rw [e] at hL
      exact ⟨hk, hn, L, mL, hL⟩
    · have e : setK a none w = w := by funext κ; by_cases h' : κ = .atom a <;> simp [setK, h', hn]
      rw [e]; exact h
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
    have c1 : fcost [Term.tuple #[.atom "open", fieldsTerm l, Term.list []]] =
        lineCost (.tuple #[.atom "open", fieldsTerm l, Term.list []]) := by
      rw [fcost_cons]; simp [fcost]
    obtain ⟨k, rpop, -, rest', -⟩ := pop_pairO (den := den) ob g sl a
    obtain ⟨k', P, acc', Q, rs, rp, -, -, uQ, sN, sA, lQ⟩ := updk_line_pairs ob mz obT mono inB subB sub ops cv resp
      (n := n + 1) (by omega) a hv vne keep g sl (by simp) ne (j := 0) (fvB 0 (none_fieldO (den := den) ob).1)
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
      (fun w => by simpa using sN w) (fun w => by simpa using sA w)
    refine ⟨bdds, _, ?_, lb, fb, fvB _ (fieldAt_okO ob g sl a), fun o => ?_, sb⟩
    · simp only [modeT] at rp rb
      simp only [rpop, rp, Lynx.Except.ok_bind]
      exact rb fun b => pure (.tuple #[b, fieldAt (.atom "open") l a])
    · rw [lit_valuesO ob g a h₀ o]
      simp only [List.mem_singleton, exists_eq_left, LongM]
      exact ⟨fun ⟨w, hw, wa⟩ => ⟨w, (inMLine_iff (negs := [])).mpr ⟨hw, by simp⟩, wa⟩,
        fun ⟨w, hw, wa⟩ => ⟨w, ((inMLine_iff (negs := [])).mp hw).1, wa⟩⟩
  · -- Otherwise, the fold over the lines.
    obtain ⟨pr, Fo, runF, hF, sF, uQ, sN, sA, lpr⟩ := updk_keep_fold ob mz obT mono inB subB sub ops cv resp hn a hv vne
      keep lines hl (by omega)
    have revW : ∀ f u, WithF B den f pr.reverse u ↔ WithF B den f pr u := fun f u => by
      simp [WithF]
    obtain ⟨bdds, rb, lb, fb, sb⟩ := tail pr.reverse (fun q mq => uQ q (List.mem_reverse.mp mq)) (by simpa using lpr)
      (fun w => (revW _ _).trans (sN w)) (fun w => (revW _ _).trans (sA w))
    refine ⟨bdds, Fo, ?_, lb, fb, hF, sF, sb⟩
    simp only [modeT] at runF rb
    simp only [pure_bind, runF, reverse1_list, Lynx.Except.ok_bind]
    exact rb fun b => pure (.tuple #[b, Fo])


/-- `map_update_static_dnf/6` for `:keep` and `:reject` of a constant at an atom key, returning the old values: when a map
lacks the key, `badkey`, and otherwise the put of the key. -/
theorem updk_keep_static_dnf {n : Nat} (hn : K + 4 ≤ n) (a : String) {v : Term} (hv : B v)
    (vne : ∃ x, den v x) (keep : Bool) (bdd : Term) (lines : List Term) (hne : lines ≠ [])
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hc : 2 * fcost lines + 2 ≤ M) :
    ∃ res, Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 4)) bdd (Term.list lines)
        (.tuple #[Term.list [.atom a], .nil, .atom "nil", .nil, .nil])
        (.tuple #[.tuple #[.atom "constant", .tuple #[v, .atom "false"]], modeT keep]) (.atom "true") (.atom "true") =
        .ok res ∧
      ((∃ L ∈ lines, LongM den L a none) → ∃ T Y, res = .tuple #[T, Y, Term.list [.tuple #[.atom "badkey", .atom a]],
        .atom "false"]) ∧
      ((¬∃ L ∈ lines, LongM den L a none) → ∃ T Y, res = .tuple #[T, Y, .nil, .atom "true"] ∧ F M T ∧
        (∀ x, den T x ↔ ∃ L ∈ lines, LongM den L a (some x)) ∧ PutMaps Ty den a (PutAt den v a) lines Y) := by
  classical
  obtain ⟨bdds, Fo, rb, lb, fb, hF, sF, sb⟩ := updk_keep_lines ob mz obT mono inB subB sub ops cv resp hn a hv vne keep
    lines hl (.atom "true") (by omega)
  obtain ⟨t, o, rfl, ht⟩ := hF
  obtain ⟨e, re, se⟩ := obT.empty1 (m := n + 3) (by omega) (sub ht)
  have optE : o = Bool.true ↔ ∃ L ∈ lines, LongM den L a none := by
    rw [← sF, fieldSem_mk]; simp
  have someE : ∀ x, den t x ↔ ∃ L ∈ lines, LongM den L a (some x) := fun x => by
    rw [← sF, fieldSem_mk]; simp
  obtain ⟨T, hT, rT, sT⟩ := (ops [] (fcost lines) (by omega)).opt_unionU ht (lvl_le mono (Nat.zero_le _) (inB ob.none))
  have rT := rT (n + 3) (by omega)
  have nonx : ∀ x, ¬den (.map []) x := fun x h => (none_fieldO (den := den) ob).2 (some x)
    (by rw [show (Term.atom "false") = boolAtom Bool.false from rfl, fieldSem_mk]; exact Or.inr ⟨x, rfl, h⟩)
  -- The old value and the errors: `badkey` when the old values are empty or a map lacks the key.
  have nk₁ : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 4))
      (.tuple #[.map [], .nil, .nil, .atom "false"]) (Term.list lines) (.cons (.atom a) .nil)
      (.tuple #[.tuple #[.atom "constant", .tuple #[v, .atom "false"]], modeT keep])
      (.atom "true") (.atom "true") (.atom "true") (.atom "true") =
      .ok (.tuple #[if e then Term.map [] else T, Term.list bdds,
        if (e || o) then Term.list [.tuple #[.atom "badkey", .atom a]] else .nil, boolAtom (!(e || o))]) := by
    have rb' : Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 3)) (Term.list lines) (.atom a)
        (.tuple #[.tuple #[.atom "constant", .tuple #[v, .atom "false"]], modeT keep]) (.atom "true") (.atom "true") =
        .ok (.tuple #[Term.list bdds, .tuple #[t, boolAtom o]]) := rb
    cases keep <;> simp only [modeT, Bool.false_eq_true, ↓reduceIte] at rb' ⊢ <;> cases e <;> cases o <;>
      simp [Elixir.Module.Types.Descr.«map_update_named_keys/8», Erlang.erlang.«element/2», Erlang.erlang.«==/2»,
        Erlang.erlang.«not/1», Erlang.lists.«foldl/3», Erlang.lists.«foldl_1/3», Erlang.erlang.«is_function/2»,
        Erlang.program.«Elixir.Module.Types.Descr:-map_update_named_keys/8-fun-0-/2».pure,
        Elixir.Module.Types.Descr.«-map_update_named_keys/8-fun-0-/9», rb', re, Elixir.Module.Types.Descr.«opt_union/2»,
        rT, Lynx.Term.isMember, boolAtom, Lynx.Except.andAlso, Lynx.Except.orElse]
    all_goals rw [show (Term.nil) = Term.list [] from rfl, append_list]; simp
  have nk₂ : ∀ acc, Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 4)) acc (Term.list lines) .nil
      (.tuple #[.tuple #[.atom "constant", .tuple #[v, .atom "false"]], modeT keep])
      (.atom "false") (.atom "true") (.atom "true") (.atom "true") = .ok acc := fun acc => by
    simp [Elixir.Module.Types.Descr.«map_update_named_keys/8», Erlang.erlang.«element/2», Erlang.erlang.«==/2»,
      Erlang.erlang.«not/1», Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]
  obtain ⟨r, rr, fr, -, sr⟩ := munion_allL obT mono sub ops (m := n + 4) (by omega) (ok := fun _ => True)
    (fun _ _ _ _ _ _ _ _ _ _ => trivial) 2 (2 * fcost lines) bdds lb (by omega) fun b mb => ⟨(fb b mb).1, by
      rcases (fb b mb).1 with ⟨k, rfl⟩ | wb
      · exact Or.inl ⟨k, rfl⟩
      · exact Or.inr (wb.mono fun _ _ => trivial)⟩
  have frT : MField Ty r := OField.mono (fun _ h => MLit.mono (fun _ h => sub h) h) fr
  have run : Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 4)) bdd (Term.list lines)
      (.tuple #[Term.list [.atom a], .nil, .atom "nil", .nil, .nil])
      (.tuple #[.tuple #[.atom "constant", .tuple #[v, .atom "false"]], modeT keep]) (.atom "true") (.atom "true") =
      .ok (.tuple #[if e then Term.map [] else T, if r = .atom "bdd_bot" then Term.map [] else .map [(.atom "map", r)],
        if (e || o) then Term.list [.tuple #[.atom "badkey", .atom a]] else .nil, boolAtom (!(e || o))]) := by
    unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
    cases keep <;> simp only [modeT, Bool.false_eq_true, ↓reduceIte] at nk₁ nk₂ ⊢ <;>
      simp [Elixir.Module.Types.Descr.«map_keys_from_negated_set/2», Erlang.erlang.«==/2», Erlang.erlang.«/=/2»,
        Lynx.Term.isMember, Erlang.erlang.«--/2», Erlang.erlang.«++/2», Erlang.erlang.«not/1», Term.list,
        Term.properList?, nk₁, nk₂, Elixir.Module.Types.Descr.«map_update_get_domains/5», Erlang.lists.«foldl/3»,
        Erlang.erlang.«is_function/2», Erlang.lists.«map/2», rr] <;>
      split
    all_goals simp <;> assumption
  refine ⟨_, run, fun h => ⟨if e then Term.map [] else T,
    if r = .atom "bdd_bot" then Term.map [] else .map [(.atom "map", r)], ?_⟩, fun h => ?_⟩
  · have : (e || o) = Bool.true := by simp [optE.mpr h]
    simp [this]
  have ho : o = Bool.false := by
    cases o
    · rfl
    · exact absurd (optE.mp rfl) h
  have he : e = Bool.false := by
    cases e
    · rfl
    · -- No map holds a value at the key, and none lacks it: there are no maps.
      obtain ⟨L, mL⟩ := List.exists_mem_of_ne_nil lines hne
      obtain ⟨w, hw⟩ := (hl L mL).2
      cases wa : w (.atom a) with
      | none => exact absurd ⟨L, mL, w, hw, wa⟩ h
      | some x => exact absurd ((someE x).mpr ⟨L, mL, w, hw, wa⟩) (se.mp rfl x)
  subst ho he
  refine ⟨T, if r = .atom "bdd_bot" then Term.map [] else .map [(.atom "map", r)], by simp, lvl_le mono (by omega) hT,
    fun x => by rw [sT, someE]; simp [nonx], r, frT, ?_, fun w => ?_⟩
  · by_cases bot : r = .atom "bdd_bot"
    · subst bot; exact Or.inr ⟨by simp, fun w => denMF_bot w⟩
    · exact Or.inl (by simp [bot])
  · rw [sr, sb]
    constructor
    · rintro (⟨hp, L, mL, x, hL⟩ | ⟨-, hn, L, mL, hL⟩)
      · exact ⟨hp, L, mL, _, hL⟩
      · exact absurd ⟨L, mL, w, hL, hn⟩ h
    · rintro ⟨hp, L, mL, o', hL⟩
      cases o' with
      | some x => exact Or.inl ⟨hp, L, mL, x, hL⟩
      | none => exact absurd ⟨L, mL, _, hL, by simp [setK]⟩ h



/-- `map_update_static/5` for `:keep` and `:reject` of a constant at an atom key, returning the old values. -/
theorem updk_keep_update_static (esem : ElemSemS B K V den (fun S => S = [])) (jops : ElemDisj B K)
    (jsem : ElemDisjSem B K V den (fun S => S = [])) {n : Nat} (hn : K + 4 ≤ n) (a : String) {v : Term} (hv : B v)
    (vne : ∃ x, den v x) (keep : Bool)
    {X : List (Term × Term)} {b : Term} (hb : mapLookup X (.atom "map") = some b) (fb : MField B b)
    (hM : 2 * (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1)) + 6 ≤ M) :
    ∃ res, Elixir.Module.Types.Descr.«map_update_static/5» (D (n + 4)) (.map X)
        (.tuple #[Term.list [.atom a], .nil, .atom "nil", .nil, .nil])
        (.tuple #[.tuple #[.atom "constant", .tuple #[v, .atom "false"]], modeT keep]) (.atom "true") (.atom "true") =
        .ok res ∧
      ((res = .atom "badmap" ∧ ∀ w, denMF B den b w = Bool.false) ∨
        (∃ w, denMF B den b w = Bool.true) ∧
        ((∃ w, denMF B den b w = Bool.true ∧ w (.atom a) = none) →
          ∃ T Y, res = .tuple #[T, Y, Term.list [.tuple #[.atom "badkey", .atom a]], .atom "false"]) ∧
        ((¬∃ w, denMF B den b w = Bool.true ∧ w (.atom a) = none) →
          ∃ T Y, res = .tuple #[T, Y, .nil, .atom "true"] ∧ F M T ∧
          (∀ x, den T x ↔ ∃ w, denMF B den b w = Bool.true ∧ w (.atom a) = some x) ∧
          PutField Ty den a (PutAt den v a) b Y)) := by
  have pf : ∀ {lines : List Term} {Y : Term}, (∀ w, denMF B den b w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w) →
      PutMaps Ty den a (PutAt den v a) lines Y → PutField Ty den a (PutAt den v a) b Y := fun {lines Y} inB' h =>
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
        have := run.symm.trans (init_val ob.mopsE ob.mdopsE esem jops jsem (m := n + 4) (by omega) rfl g sl (negs := []) (by simp)
          fun w hw => absurd ⟨w, hw⟩ none)
        simp [boolAtom] at this
      obtain ⟨w₀, h₀⟩ := ne
      have hl : ∀ L ∈ [Term.tuple #[tag, fieldsTerm l, Term.list []]], MLine B L ∧ ∃ w, InMLine den L w := by
        intro L mL
        rw [List.mem_singleton] at mL; subst mL
        exact ⟨⟨tag, l, [], rfl, g, sl, by simp⟩, w₀, inMLine_iff.mpr ⟨h₀, fun N mN => by simp at mN⟩⟩
      obtain ⟨res, rY, hbad, hgood⟩ := updk_keep_static_dnf ob mz obT mono inB subB sub ops cv resp hn a hv vne keep (.tuple #[.integer k, tag, fieldsTerm l]) _
        (by simp) hl (by rw [fcost_cons, lineCost_eq]; simp [fcost]; omega)
      have inBd : ∀ w, denMF B den (.tuple #[.integer k, tag, fieldsTerm l]) w = Bool.true ↔
          ∃ L ∈ [Term.tuple #[tag, fieldsTerm l, Term.list []]], InMLine den L w := fun w => by
        rw [sem]
        simp only [List.mem_singleton, exists_eq_left]
        exact ⟨fun h => inMLine_iff.mpr ⟨h, fun N mN => by simp at mN⟩, fun h => (inMLine_iff.mp h).1⟩
      refine ⟨res, ?_, Or.inr ⟨⟨w₀, (sem w₀).mpr h₀⟩, fun h => hbad ((longM_iff inBd a none).mpr h), fun h => ?_⟩⟩
      · unfold Elixir.Module.Types.Descr.«map_update_static/5»
        simp [getMapKeys_single, hb, Elixir.Module.Types.Descr.«map_leaf_empty?/1»,
          Elixir.Module.Types.Descr.«map_line_empty?/3», run, Lynx.Term.isMember, boolAtom]
        simpa [Term.list] using rY
      · obtain ⟨T, Y, rfl, hT, sT, pY⟩ := hgood fun h' => h ((longM_iff inBd a none).mp h')
        exact ⟨T, Y, rfl, hT, fun x => (sT x).trans (longM_iff inBd a (some x)), pf inBd pY⟩
    · refine ⟨.atom "badmap", ?_, Or.inl ⟨rfl, fun w => ?_⟩⟩
      · unfold Elixir.Module.Types.Descr.«map_update_static/5»
        simp [getMapKeys_single, hb, Elixir.Module.Types.Descr.«map_leaf_empty?/1»,
          Elixir.Module.Types.Descr.«map_line_empty?/3», run, Lynx.Term.isMember, boolAtom]
      · cases h : denMF B den (.tuple #[.integer k, tag, fieldsTerm l]) w
        · rfl
        · obtain ⟨N, mN, -⟩ := init_sound ob.mopsE ob.mdopsE esem.soundS jops (m := n + 4) (by omega) rfl g sl (negs := []) (by simp) run w
            ((sem w).mp h)
          simp at mN
  · have wb : Bdd (MLit B) b := by
      rcases fb with ⟨k, rfl⟩ | wb
      · exact absurd ⟨_, _, _, rfl⟩ three
      · exact wb
    obtain ⟨lines, rl, hl, sl⟩ := dnf_neg_map (den := den) ob.mopsE ob.mdopsE esem jops jsem rfl (m := n + 4) (by omega) wb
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
      obtain ⟨res, rY, hbad, hgood⟩ := updk_keep_static_dnf ob mz obT mono inB subB sub ops cv resp hn a hv vne keep b
        (L :: rest) (by simp) hl (by omega)
      obtain ⟨w₀, h₀⟩ := (hl L List.mem_cons_self).2
      refine ⟨res, ?_, Or.inr ⟨⟨w₀, (inBd w₀).mpr ⟨L, List.mem_cons_self, h₀⟩⟩,
        fun h => hbad ((longM_iff inBd a none).mpr h), fun h => ?_⟩⟩
      · unfold Elixir.Module.Types.Descr.«map_update_static/5»
        rcases wb.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h', lit, c, u, d, rfl⟩
        · simpa [getMapKeys_single, hb, rl, Term.list] using rY
        · simpa [getMapKeys_single, hb, rl, Term.list] using rY
        · exact absurd ⟨_, _, _, rfl⟩ three
        · simpa [getMapKeys_single, hb, rl, Term.list] using rY
      · obtain ⟨T, Y, rfl, hT, sT, pY⟩ := hgood fun h' => h ((longM_iff inBd a none).mp h')
        exact ⟨T, Y, rfl, hT, fun x => (sT x).trans (longM_iff inBd a (some x)), pf inBd pY⟩



end


/-! `map_update/5` with `:keep` and `:reject` at an atom key of a static map type of a group. -/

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

/-- `map_update_unchecked/4` for `:keep` and `:reject` of a constant at an atom key of a static map type of a group,
returning the old values: `:badmap` on types not only of maps, `badkey` when one of its maps lacks the key, otherwise
the values at the key of the maps of its map field, in the top level, and the maps of the put. -/
theorem g_keep_map {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sD : mapLookup X (.atom "dynamic") = none) (a : String) {v : Term} (hv : TDA Nd L N n v)
    (vne : ∃ x, TDen Nd Ty v x) (keep : Bool)
    (hM : ∀ b, mapLookup X (.atom "map") = some b → 2 * (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1)) + 6 ≤ M)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 8 ≤ m) :
    ∃ res, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X)
        (.tuple #[Term.list [.atom a], .nil, .atom "nil", .nil, .nil])
        (.tuple #[.tuple #[.atom "constant", .tuple #[v, .atom "false"]], modeT keep]) (.atom "true") = .ok res ∧
      ((res = .atom "badmap" ∧ ¬MOnlyT Nd Tp X) ∨
        MOnlyT Nd Tp X ∧ ∃ b, mapLookup X (.atom "map") = some b ∧ MField (TDA Nd L N n) b ∧
        ((∃ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true ∧ w (.atom a) = none) →
          res = .tuple #[.atom "error", Term.list [.tuple #[.atom "badkey", .atom a]]]) ∧
        ((¬∃ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true ∧ w (.atom a) = none) →
        ∃ T Y, res = .tuple #[T, Y, .nil] ∧
          F M T ∧
          (∀ x, TDen Nd Ty T x ↔ ∃ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true ∧ w (.atom a) = some x) ∧
          PutField Ty (TDen Nd Ty) a (PutAt (TDen Nd Ty) v a) b Y)) := by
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
      obtain ⟨res, run, ⟨rfl, emp⟩ | ⟨⟨w₀, hw₀⟩, hbad, hgood⟩⟩ := updk_keep_update_static ob' mz obT' mono inB
        subB sub ops' cv resp esem jops jsem (n := k + 4) (by omega) a hv vne keep hb fb (hM b hb)
      · refine ⟨.atom "badmap", ?_, Or.inl ⟨rfl, fun h => ?_⟩⟩
        · simp [key, mo, run, Lynx.Except.andAlso, bad, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»]
        · obtain ⟨-, w, hw⟩ := only.mp h
          rw [emp w] at hw; cases hw
      by_cases hl : ∃ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true ∧ w (.atom a) = none
      · obtain ⟨T, Y, rfl⟩ := hbad hl
        refine ⟨_, ?_, Or.inr ⟨only.mpr ⟨restE, w₀, hw₀⟩, b, rfl, fb, fun _ => rfl, fun h => absurd hl h⟩⟩
        simp [key, mo, run, Lynx.Except.andAlso, Lynx.Term.isMember]
      · obtain ⟨T, Y, rfl, hT, sT, pY⟩ := hgood hl
        refine ⟨_, ?_, Or.inr ⟨only.mpr ⟨restE, w₀, hw₀⟩, b, rfl, fb, fun h => absurd h hl,
          fun _ => ⟨T, Y, rfl, hT, sT, pY⟩⟩⟩
        simp [key, mo, run, Lynx.Except.andAlso, Lynx.Term.isMember]
    · rw [bp_false.mpr restE] at mo
      refine ⟨.atom "badmap", ?_, Or.inl ⟨rfl, fun h => restE (only.mp h).1⟩⟩
      simp [key, mo, Lynx.Except.andAlso, bad, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1», boolAtom]

/-- `map_update/5` for `:keep` and `:reject` of a static value at a single atom key of a static map type of a group,
returning the old values (see `g_keep_map`). -/
theorem g_update_keep_map {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sD : mapLookup X (.atom "dynamic") = none) (a : String) {v : Term} (hv : TDA Nd L N n v)
    (vne : ∃ x, TDen Nd Ty v x) (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    (keep : Bool)
    (hM : ∀ b, mapLookup X (.atom "map") = some b → 2 * (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1)) + 6 ≤ M)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 8 ≤ m) :
    ∃ res, Elixir.Module.Types.Descr.«map_update/5» (D m) (.map X) (atomT a) v (modeT keep) (.atom "true") = .ok res ∧
      ((res = .atom "badmap" ∧ ¬MOnlyT Nd Tp X) ∨
        MOnlyT Nd Tp X ∧ ∃ b, mapLookup X (.atom "map") = some b ∧ MField (TDA Nd L N n) b ∧
        ((∃ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true ∧ w (.atom a) = none) →
          res = .tuple #[.atom "error", Term.list [.tuple #[.atom "badkey", .atom a]]]) ∧
        ((¬∃ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true ∧ w (.atom a) = none) →
        ∃ T Y, res = .tuple #[T, Y, .nil] ∧
          F M T ∧
          (∀ x, TDen Nd Ty T x ↔ ∃ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true ∧ w (.atom a) = some x) ∧
          PutField Ty (TDen Nd Ty) a (PutAt (TDen Nd Ty) v a) b Y)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨res, run, h⟩ := g_keep_map pl sp sp' up tr mapC mono inF sub ops lift obT hX sD a hv vne keep hM hm
  refine ⟨res, ?_, h⟩
  unfold Elixir.Module.Types.Descr.«map_update/5»
  simp only [modeT] at run ⊢
  rcases sv with rfl | ⟨Z, rfl, sZ⟩ <;> cases keep
  all_goals simp only [Bool.false_eq_true, ↓reduceIte] at run
  · simp [Lynx.Term.isMember, Erlang.erlang.«is_boolean/1», Erlang.erlang.«=:=/2», split_one, run,
      Lynx.Term.getMapKeys]
  · simp [Lynx.Term.isMember, Erlang.erlang.«is_boolean/1», Erlang.erlang.«=:=/2», split_one, run,
      Lynx.Term.getMapKeys]
  · simp [Lynx.Term.isMember, Erlang.erlang.«is_boolean/1», Erlang.erlang.«=:=/2», split_one, run,
      getMapKeys_single, sZ]
  · simp [Lynx.Term.isMember, Erlang.erlang.«is_boolean/1», Erlang.erlang.«=:=/2», split_one, run,
      getMapKeys_single, sZ]

end


/-- Updating an atom key of a static map type of a group with `:keep` or `:reject` and a non-empty static value: `badkey`
when fetching the key does, and otherwise the put, no errors, and the values `map_get/2` gives at the key. -/
theorem g_update_missing {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {map value : Term} (ct : Canonical map) (cv : Canonical value)
    (h : «arrows_static?/2» map (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true")) (a : String) (keep : Bool) :
    ∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«empty?/1» (D m) value = .ok (.atom "false") →
      ∃ resP, Elixir.Module.Types.Descr.«map_put_key/3» (D m) map (.atom a) value = .ok resP ∧
      (resP = .atom "badmap" ∨ ∃ Y resF, resP = .tuple #[.atom "ok", Y] ∧
        Elixir.Module.Types.Descr.«map_fetch_key/2» (D m) map (.atom a) = .ok resF ∧
        ((resF = .atom "badkey" ∧
          Elixir.Module.Types.Descr.«map_update/5» (D m) map (atomT a) value (modeT keep) (.atom "true") =
            .ok (.tuple #[.atom "error", Term.list [.tuple #[.atom "badkey", .atom a]]])) ∨
        ((∃ e, resF = .tuple #[.atom "false", e]) ∧ ∃ T Y' G T',
          Elixir.Module.Types.Descr.«map_update/5» (D m) map (atomT a) value (modeT keep) (.atom "true") =
            .ok (.tuple #[T, Y', .nil]) ∧
          Elixir.Module.Types.Descr.«equal?/2» (D m) Y' Y = .ok (.atom "true") ∧
          Elixir.Module.Types.Descr.«map_get/2» (D m) map (atomT a) = .ok G ∧ «got/1» G = .ok T' ∧
          Elixir.Module.Types.Descr.«equal?/2» (D m) T T' = .ok (.atom "true")))) := by
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_put_setup cn rn [map, value]
  obtain ⟨tT, st⟩ := arrows_static_tda cn mt (n + 1) h ct (hx _ (by simp))
  obtain ⟨tV, sV⟩ := arrows_static_tda cn mt n hv cv (hx _ (by simp))
  rcases st with rfl | ⟨X, rfl, sD⟩
  · exact ⟨0, fun m _ _ => ⟨_, by simp [Elixir.Module.Types.Descr.«map_put_key/3»], Or.inl rfl⟩⟩
  obtain ⟨K₀, pl⟩ := pkL (n + 1)
  obtain ⟨M₁, hM₁⟩ := put_bound X
  obtain ⟨M₂, hM₂⟩ := get_bound X [.atom a] [] (.atom "nil")
  obtain ⟨M₃, hM₃⟩ := fetch_key_bound X
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, ops, lift, obT⟩ :=
    lev (n + 1 + 1) (2 * M₁ + M₂ + M₃ + 2)
  have tyV : Ty value := sub (inF (tda_mono (Nat.le_succ _) tV))
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kb + 8, fun m hm hne => ?_⟩
  have vne : ∃ x, TDen Nd Ty value x := by
    rw [g_empty1T sp tyV (m := m) (by omega)] at hne
    exact Classical.not_forall_not.mp (bp_false.mp (boolAtom_inj (q := Bool.false) (Except.ok.inj hne)))
  obtain ⟨resP, runP, ⟨rfl, -⟩ | ⟨Y, b, rfl, onlyP, hb, fb, pY⟩⟩ := g_put_map pl sp sp' up tr mapC mono inF sub ops
    lift obT tT sD a tyV sV (fun b hb => by have := hM₁ b hb; omega) hm
  · exact ⟨_, runP, Or.inl rfl⟩
  obtain ⟨resU, runU, ⟨rfl, nU⟩ | ⟨-, b', hb', -, hbad, hgood⟩⟩ := g_update_keep_map pl sp sp' up tr mapC mono inF sub
    ops lift obT tT sD a tV vne sV keep (fun b hb => by have := hM₁ b hb; omega) hm
  · exact absurd onlyP nU
  rw [hb] at hb'
  cases hb'
  obtain ⟨resF, runF, ⟨rfl, nF⟩ | ⟨rfl, -, b'', hb'', w, hw, wa⟩ | ⟨e, b'', rfl, -, -, hb'', all, -⟩⟩ :=
    g_fetch_key pl sp sp' up tr mapC mono inF sub (fun i hi => ops [] i hi) lift tT sD a
      (fun b hb => by have := hM₃ b hb; omega) (m := m) (by omega)
  · exact absurd onlyP nF
  · rw [hb] at hb''
    cases hb''
    exact ⟨_, runP, Or.inr ⟨Y, _, rfl, runF, Or.inl ⟨rfl, by rw [runU, hbad ⟨w, hw, wa⟩]⟩⟩⟩
  rw [hb] at hb''
  cases hb''
  have nlack : ¬∃ w, denMF (TDA Nd L N (n + 1)) (TDen Nd Ty) b w = Bool.true ∧ w (.atom a) = none :=
    fun ⟨w, hw, wa⟩ => by
      obtain ⟨x, hx, -⟩ := all w hw
      rw [wa] at hx; cases hx
  obtain ⟨T, Y', rfl, hT, sT, pY'⟩ := hgood nlack
  have eqY := gT_eq_true sp' (putField_tp sp up mapC pY') (putField_tp sp up mapC pY) (m := m) (by omega)
    fun w => ⟨updf_putField_same sp sp' up tr pY' pY w, updf_putField_same sp sp' up tr pY pY' w⟩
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
    refine ⟨_, runP, Or.inr ⟨Y, _, rfl, runF, Or.inr ⟨⟨e, rfl⟩, T, Y', _, .map [], runU, eqY, runG,
      by simp [«got/1», Elixir.Module.Types.Descr.«none/0»], ?_⟩⟩⟩
    refine gT_eq_true sp (sub hT) (sub (fN 0)) (m := m) (by omega) fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨w, hw, wa⟩ := (sT x).mp hx
      rw [noKey w hw _ ((updf_splitKey_one a _).mpr rfl)] at wa
      cases wa
    · exact absurd hx (obT.den_none x)
  · rw [hb] at hb''
    cases hb''
    refine ⟨_, runP, Or.inr ⟨Y, _, rfl, runF, Or.inr ⟨⟨e, rfl⟩, T, Y', _, T', runU, eqY, runG,
      by simp [«got/1», pure, Except.pure], ?_⟩⟩⟩
    refine gT_eq_true sp (sub hT) (sub hT') (m := m) (by omega) fun x => ?_
    rw [sT, sT']
    exact ⟨fun ⟨w, hw, wa⟩ => ⟨w, hw, _, (updf_splitKey_one a _).mpr rfl, wa⟩,
      fun ⟨w, hw, κ, hκ, wκ⟩ => by rw [(updf_splitKey_one a κ).mp hκ] at wκ; exact ⟨w, hw, wκ⟩⟩

end Elixir.STTDescrProofsTest.Nest
