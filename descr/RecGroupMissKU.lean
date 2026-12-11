module

public import Erlang.program
public import RecGroupUpdOldK
public import RecGroupUpdLawsBW
public import RecGroupUpdAtoms

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update/5` with `:keep` and `:reject` of a static value at the type of a list of atoms, on a static map type of
a recursive group: the errors are `badkey` for the atoms some map lacks, and the update is found when some atom no map
lacks (the phase-1 `keep_atoms_dnf`, `keep_atoms_static`, `update_keep_atoms` over leveled classes). -/

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4))
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S) (inB : ∀ {a}, B a → F 0 a)
  (cv : ∀ {x}, MField B x → ∀ w, denMF B den x w = denMF Ty den x w)
include ob mz obT mono sub fT fN ops inB cv

/-- The errors of the atoms some map of the lines lacks. -/
abbrev errsKU (A : List String) (lk : String → Bool) : Term :=
  Term.list ((A.filter lk).reverse.map fun a => Term.tuple #[.atom "badkey", .atom a])

/-- `map_update_static_dnf/6` for `:keep` and `:reject` of a constant at a list of required atoms: `badkey` for the
atoms some map lacks, and found when some atom no map lacks. -/
theorem dnf_atoms_errKU {n : Nat} (hn : K + 4 ≤ n) {v : Term} (hv : B v) (vne : ∃ x, den v x) (keep : Bool)
    (bdd : Term) (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hne : lines ≠ [])
    (A : List String) (lk : String → Bool) (hlk : ∀ a, lk a = Bool.true ↔ Lacking den lines a)
    (hM : 2 * fcost lines + A.length ≤ M) (r : Term)
    (h : Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
      (splitT (A.map Term.atom) (.atom "nil") (([] : List String).map Term.atom)) (keepOp v keep) (.atom "true")
      (.atom "true") = .ok r) :
    ∃ T Y f, r = .tuple #[T, Y, errsKU A lk, boolAtom f] ∧ (f = Bool.true ↔ ∃ a ∈ A, ¬Lacking den lines a) := by
  obtain ⟨B', f', T', Er', e0, -, -, fT', eT', -, -⟩ := named_keepUG ob mz obT mono sub fT fN ops inB cv (n := n + 2)
    (by omega) hv vne keep lines hl hne Bool.true Bool.true lk hlk (by omega) _ (Nat.le_refl _) A [] Bool.false (.map []) .nil
    (fcost lines) (fN _) (Nat.le_refl _) (by omega)
  have eE := eT' [] rfl
  simp only [ite_true, List.append_nil] at eE
  subst eE
  have e1' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6))
      (.tuple #[T', Term.list B', Term.list ((A.filter lk).reverse.map fun a => Term.tuple #[.atom "badkey", .atom a]),
        boolAtom f']) (Term.list lines) .nil (keepOp v keep) (.atom "false") (.atom "true") (.atom "true")
        (.atom "true") = .ok (.tuple #[T', Term.list B', Term.list ((A.filter lk).reverse.map
          fun a => Term.tuple #[.atom "badkey", .atom a]), boolAtom f']) := by
    simp [Elixir.Module.Types.Descr.«map_update_named_keys/8», Erlang.erlang.«element/2», Erlang.erlang.«==/2»,
      Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2», Lynx.Except.orElse]
  have e0' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6)) (.tuple #[.map [], .nil, .nil, .atom "false"])
      (Term.list lines) (Term.list (A.map Term.atom)) (keepOp v keep) (.atom "true") (.atom "true") (.atom "true")
      (.atom "true") = .ok (.tuple #[T', Term.list B', Term.list ((A.filter lk).reverse.map
          fun a => Term.tuple #[.atom "badkey", .atom a]), boolAtom f']) := by simpa using e0
  have e00 : ∀ L : List Term, List.foldl (fun acc y => List.eraseP (fun x => decide (compareExact (x.fuel y) x y = .eq)) acc)
      ([] : List Term) L = [] := fun L => by induction L <;> simp_all
  have mm : Erlang.erlang.«--/2» .nil (Term.list (A.map Term.atom)) = .ok .nil := by
    simp [Erlang.erlang.«--/2», Term.properList?, e00, Term.list]
  have mm0 : Erlang.erlang.«--/2» .nil .nil = .ok .nil := by simp [Erlang.erlang.«--/2», Term.properList?, Term.list]
  have run : Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
      (splitT (A.map Term.atom) (.atom "nil") (([] : List String).map Term.atom)) (keepOp v keep) (.atom "true")
      (.atom "true") = (Elixir.Module.Types.Descr.«map_union_all/1» (D (n + 6)) (Term.list B') >>= fun u =>
        match u with
        | .atom "bdd_bot" => .ok (.tuple #[T', .map [],
            Term.list ((A.filter lk).reverse.map fun a => Term.tuple #[.atom "badkey", .atom a]), boolAtom f'])
        | u => .ok (.tuple #[T', .map [(.atom "map", u)],
            Term.list ((A.filter lk).reverse.map fun a => Term.tuple #[.atom "badkey", .atom a]), boolAtom f'])) := by
    unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
    cases keep <;>
    simp [splitT, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2», Erlang.erlang.«==/2», Erlang.erlang.«/=/2»,
      Lynx.Term.isMember, mm, mm0, Erlang.erlang.«++/2»,
      Elixir.Module.Types.Descr.«map_update_get_domains/5», Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»,
      Erlang.lists.«map/2», Lynx.Except.orElse, Lynx.Except.andAlso, modeT, keepOp]
    all_goals
      have e0'' := e0'
      have e1'' := e1'
      simp only [keepOp, modeT, Bool.false_eq_true, ↓reduceIte] at e0'' e1''
      rw [e0'']
      simp only [Lynx.Except.ok_bind]
      rw [e1'']
      simp only [Lynx.Except.ok_bind, List.map_reverse]
      rfl
  have hf : f' = Bool.true ↔ ∃ a ∈ A, ¬Lacking den lines a := by rw [fT']; simp
  rw [run] at h
  cases hu : Elixir.Module.Types.Descr.«map_union_all/1» (D (n + 6)) (Term.list B') with
  | error e => rw [hu] at h; cases h
  | ok u =>
    rw [hu] at h
    simp only [Lynx.Except.ok_bind] at h
    split at h
    · exact ⟨T', _, f', (Except.ok.inj h).symm, hf⟩
    · exact ⟨T', _, f', (Except.ok.inj h).symm, hf⟩

/-- `map_update_static/5` for `:keep` and `:reject` of a static value at a list of required atoms, on a map field:
`:badmap`, or `badkey` for the atoms some map of the field lacks, and found when some atom no map lacks. -/
theorem atoms_static_errKU (esem : ElemSemS B K V den (fun S => S = [])) (jops : ElemDisj B K)
    (jsem : ElemDisjSem B K V den (fun S => S = [])) {n : Nat} (hn : K + 4 ≤ n) {v : Term} (hv : B v)
    (vne : ∃ x, den v x) (keep : Bool) (A : List String)
    {X : List (Term × Term)} {b : Term} (hb : mapLookup X (.atom "map") = some b) (fb : MField B b)
    (lk : String → Bool) (hlk : ∀ a, lk a = Bool.true ↔ ∃ w, denMF B den b w = Bool.true ∧ w (.atom a) = none)
    (hM : 2 * (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) + A.length ≤ M) (res : Term)
    (run : Elixir.Module.Types.Descr.«map_update_static/5» (D (n + 6)) (.map X)
      (splitT (A.map Term.atom) (.atom "nil") (([] : List String).map Term.atom)) (keepOp v keep) (.atom "true")
      (.atom "true") = .ok res) :
    res = .atom "badmap" ∨ ∃ T Y f, res = .tuple #[T, Y, errsKU A lk, boolAtom f] ∧
      (∃ w, denMF B den b w = Bool.true) ∧ (f = Bool.true ↔ ∃ a ∈ A, ¬∃ w, denMF B den b w = Bool.true ∧ w (.atom a) = none) := by
  have conv : ∀ {lines : List Term}, (∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) → lines ≠ [] →
      (∀ w, denMF B den b w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w) →
      2 * fcost lines + A.length ≤ M → ∀ r,
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) b (Term.list lines)
        (splitT (A.map Term.atom) (.atom "nil") (([] : List String).map Term.atom)) (keepOp v keep) (.atom "true")
        (.atom "true") = .ok r →
      ∃ T Y f, r = .tuple #[T, Y, errsKU A lk, boolAtom f] ∧
        (f = Bool.true ↔ ∃ a ∈ A, ¬∃ w, denMF B den b w = Bool.true ∧ w (.atom a) = none) := by
    intro lines hl hne sl hc r h
    obtain ⟨T, Y, f, rfl, hf⟩ := dnf_atoms_errKU ob mz obT mono sub fT fN ops inB cv hn hv vne keep b lines hl hne A lk
      (fun a => (hlk a).trans (longM_iff sl a none).symm) hc r h
    exact ⟨T, Y, f, rfl, by rw [hf]; simp only [Lacking, longM_iff sl]⟩
  by_cases three : ∃ k x y, b = .tuple #[k, x, y]
  · obtain ⟨k₀, x₀, y₀, e₀⟩ := three
    obtain ⟨k, tag, l, rfl, g, sl⟩ := mfield_three fb e₀
    have sem : ∀ w, denMF B den (.tuple #[.integer k, tag, fieldsTerm l]) w = Bool.true ↔ MSem den tag l w :=
      fun w => denMF_leaf ob sl g w
    obtain ⟨e, ri⟩ := init_total ob.mopsE ob.mdopsE jops [] g.plain (fun e me => (sl.1 e me).2) (negs := []) (by simp)
    have ri : Elixir.Module.Types.Descr.«map_line_empty?/4» (D (n + 6)) tag (fieldsTerm l) .nil (.map []) =
        .ok (boolAtom e) := ri (n + 6) (by omega)
    cases e
    · have ne : ∃ w, MSem den tag l w := Classical.byContradiction fun none => by
        have := ri.symm.trans (init_val ob.mopsE ob.mdopsE esem jops jsem (m := n + 6) (by omega) rfl g sl
          (negs := []) (by simp) fun w hw => absurd ⟨w, hw⟩ none)
        simp [boolAtom] at this
      obtain ⟨w₀, h₀⟩ := ne
      have hl : ∀ L ∈ [Term.tuple #[tag, fieldsTerm l, Term.list []]], MLine B L ∧ ∃ w, InMLine den L w := by
        intro L mL
        rw [List.mem_singleton] at mL; subst mL
        exact ⟨⟨tag, l, [], rfl, g, sl, by simp⟩, w₀, inMLine_iff.mpr ⟨h₀, fun N mN => by simp at mN⟩⟩
      have inB' : ∀ w, denMF B den (.tuple #[.integer k, tag, fieldsTerm l]) w = Bool.true ↔
          ∃ L ∈ [Term.tuple #[tag, fieldsTerm l, Term.list []]], InMLine den L w := fun w => by
        rw [sem]
        simp only [List.mem_singleton, exists_eq_left]
        exact ⟨fun h => inMLine_iff.mpr ⟨h, fun N mN => by simp at mN⟩, fun h => (inMLine_iff.mp h).1⟩
      have unf : Elixir.Module.Types.Descr.«map_update_static/5» (D (n + 6)) (.map X)
          (splitT (A.map Term.atom) (.atom "nil") (([] : List String).map Term.atom)) (keepOp v keep) (.atom "true")
          (.atom "true") =
          Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) (.tuple #[.integer k, tag, fieldsTerm l])
            (Term.list [Term.tuple #[tag, fieldsTerm l, Term.list []]])
            (splitT (A.map Term.atom) (.atom "nil") (([] : List String).map Term.atom))
            (keepOp v keep) (.atom "true") (.atom "true") := by
        unfold Elixir.Module.Types.Descr.«map_update_static/5»
        simp [getMapKeys_single, hb, Elixir.Module.Types.Descr.«map_leaf_empty?/1»,
          Elixir.Module.Types.Descr.«map_line_empty?/3», ri, Lynx.Term.isMember, boolAtom, Term.list]
      rw [unf] at run
      have hc : fcost [Term.tuple #[tag, fieldsTerm l, Term.list []]] ≤
          sizeOf (Term.tuple #[.integer k, tag, fieldsTerm l]) *
            (sizeOf (Term.tuple #[.integer k, tag, fieldsTerm l]) +
              2 ^ sizeOf (Term.tuple #[.integer k, tag, fieldsTerm l]) + 1) + 2 := by
        rw [fcost_cons, lineCost_eq]; simp only [fcost, List.map_nil, List.sum_nil, List.length_nil, Nat.pow_zero]; omega
      obtain ⟨T, Y, f, e, hf⟩ := conv hl (by simp) inB' (by omega) res run
      exact Or.inr ⟨T, Y, f, e, ⟨w₀, (sem w₀).mpr h₀⟩, hf⟩
    · left
      unfold Elixir.Module.Types.Descr.«map_update_static/5» at run
      simp [getMapKeys_single, hb, Elixir.Module.Types.Descr.«map_leaf_empty?/1»,
        Elixir.Module.Types.Descr.«map_line_empty?/3», ri, Lynx.Term.isMember, boolAtom] at run
      exact run.symm
  · have wb : Bdd (MLit B) b := by
      rcases fb with ⟨k, rfl⟩ | wb
      · exact absurd ⟨_, _, _, rfl⟩ three
      · exact wb
    obtain ⟨lines, rl, hl, sl⟩ := dnf_neg_map (den := den) ob.mopsE ob.mdopsE esem jops jsem rfl wb
    have rl := rl (n + 6) (by omega)
    have inB' : ∀ w, denMF B den b w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w := fun w => by
      rw [denMF_bdd wb]; exact sl w
    cases lines with
    | nil =>
      left
      unfold Elixir.Module.Types.Descr.«map_update_static/5» at run
      rcases wb.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h', lit, c, u, d, rfl⟩
      · simp [getMapKeys_single, hb, rl, Term.list] at run; exact run.symm
      · simp [getMapKeys_single, hb, rl, Term.list] at run; exact run.symm
      · exact absurd ⟨_, _, _, rfl⟩ three
      · simp [getMapKeys_single, hb, rl, Term.list] at run; exact run.symm
    | cons L rest =>
      have unf : Elixir.Module.Types.Descr.«map_update_static/5» (D (n + 6)) (.map X)
          (splitT (A.map Term.atom) (.atom "nil") (([] : List String).map Term.atom)) (keepOp v keep) (.atom "true")
          (.atom "true") =
          Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) b (Term.list (L :: rest))
            (splitT (A.map Term.atom) (.atom "nil") (([] : List String).map Term.atom)) (keepOp v keep)
            (.atom "true") (.atom "true") := by
        unfold Elixir.Module.Types.Descr.«map_update_static/5»
        rcases wb.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h', lit, c, u, d, rfl⟩
        · simp [getMapKeys_single, hb, rl, Term.list]
        · simp [getMapKeys_single, hb, rl, Term.list]
        · exact absurd ⟨_, _, _, rfl⟩ three
        · simp [getMapKeys_single, hb, rl, Term.list]
      rw [unf] at run
      have cost := (dnf_neg_map_fcost (den := den) ob.mopsE ob.mdopsE esem jops jsem rfl (m := n + 6) (by omega) wb
        rl).1
      obtain ⟨w₀, h₀⟩ := (hl L List.mem_cons_self).2
      obtain ⟨T, Y, f, e, hf⟩ := conv hl (by simp) inB' (by omega) res run
      exact Or.inr ⟨T, Y, f, e, ⟨w₀, (inB' w₀).mpr ⟨L, List.mem_cons_self, h₀⟩⟩, hf⟩

end

/-! `map_update/5` at a list of atoms of a static map type of a group. -/

section
variable {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀)
  {Fn Ty Tp : Term → Prop} {K Kp Kl Kb M : Nat} (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  (mapC : ∀ {x}, MapC Fn Ty x → Tp x) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inF : ∀ {a}, TDA Nd L N (n + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S)
  (lift : ∀ {x}, TDA Nd L N (n + 1) x → ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w)
  (obT : OptBase Ty GW (gdw Ty Nd nodeExp) Kb)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
include pl sp sp' up tr mapC mono inF sub ops lift obT fT fN

/-- `map_update/5` for `:keep` and `:reject` of a non-empty static value at a list of required atoms, on a static map
type of a group: `:badmap`, or the errors of the atoms some map lacks, with the updated maps when some atom no map
lacks and an error otherwise. -/
theorem g_update_atoms_errKU {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sD : mapLookup X (.atom "dynamic") = none) {key v : Term} (A : List String)
    (hv : TDA Nd L N n v) (vne : ∃ x, TDen Nd Ty v x)
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none) (keep : Bool)
    (lk : String → Bool) (hlk : ∀ b, mapLookup X (.atom "map") = some b → ∀ a,
      lk a = Bool.true ↔ ∃ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true ∧ w (.atom a) = none)
    (hMo : ∀ b, mapLookup X (.atom "map") = some b →
      2 * (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) + A.length ≤ M)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m)
    (hk : Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key =
      .ok (splitT (A.map Term.atom) (.atom "nil") (([] : List String).map Term.atom))) {r : Term}
    (run : Elixir.Module.Types.Descr.«map_update/5» (D m) (.map X) key v (modeT keep) (.atom "true") = .ok r) :
    r = .atom "badmap" ∨ ∃ b, MOnlyT Nd Tp X ∧ mapLookup X (.atom "map") = some b ∧ ∃ (T Y : Term) (f : Bool),
      ((f = Bool.true ∧ r = .tuple #[T, Y, errsKU A lk]) ∨
        (f = Bool.false ∧ r = .tuple #[.atom "error", errsKU A lk])) ∧
      (f = Bool.true ↔ ∃ a ∈ A, ¬∃ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true ∧ w (.atom a) = none) := by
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
  have cv : ∀ {x}, MField (TDA Nd L N n) x → ∀ w, denMF (TDA Nd L N n) (TDen Nd Ty) x w = denMF Ty (TDen Nd Ty) x w :=
    fun fx w => denMF_subC sp.gc subB (show K + 3 ≤ K + K₀ + 3 by omega) (pl.gc.ops.mono (by omega))
      ((⟨pl.gc.diff⟩ : ElemDiff (TDA Nd L N n) K₀).mono (by omega)) fx w
  have opsA : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) S :=
    fun S i hi => (ops S i hi).restrict id id id (by omega)
  have upd : Elixir.Module.Types.Descr.«map_update/5» (D m) (.map X) key v (modeT keep) (.atom "true") =
      Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X)
        (splitT (A.map Term.atom) (.atom "nil") (([] : List String).map Term.atom)) (keepOp v keep) (.atom "true") := by
    unfold Elixir.Module.Types.Descr.«map_update/5»
    rcases sv with rfl | ⟨Z, rfl, sZ⟩
    · cases keep <;> simp [Lynx.Term.isMember, Erlang.erlang.«is_boolean/1», Erlang.erlang.«=:=/2», hk,
        Lynx.Term.getMapKeys, modeT, keepOp]
    · cases keep <;> simp [Lynx.Term.isMember, Erlang.erlang.«is_boolean/1», Erlang.erlang.«=:=/2», hk,
        getMapKeys_single, sZ, modeT, keepOp]
  rw [upd] at run
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 10 := ⟨m - 10, by omega⟩
  have sX : DescrT Nd L N n X := tda_succ_fields pl.pk.gc.shape hX
  rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def] at run
  simp only [Erlang.maps.«take/2», sD] at run
  cases hb : mapLookup X (.atom "map") with
  | none =>
    left
    simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, hb, Lynx.Except.andAlso,
      Erlang.program.«Elixir.Module.Types.Descr:-map_update_unchecked/4-fun-0-/1».pure,
      Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»] at run
    exact run.symm
  | some b =>
    have fb : MField (TDA Nd L N n) b := fieldC_map (sX.fields "map" b hb)
    have hR : TDA Nd L N (n + 1) (.map (rmM X)) := tda_map (descrC_rmM sX) (hashD_rmM (tda_hashD hX))
    have rE := g_empty1T sp' (up (sub (inF hR))) (m := k + 10) (by omega)
    have sR : ∀ w, TDen Nd Tp (.map (rmM X)) w ↔
        TDen Nd Tp (.map X) w ∧ (gptW Tp Nd nodeExp w).1.1 ≠ "map" := fun w => by
      rw [TDen, TDen, gdw_map_iff sp'.gc, gdw_map_iff sp'.gc, lookup_rmM]
      by_cases h : (gptW Tp Nd nodeExp w).1.1 = "map"
      · simp [h, dn_none]
      · simp [h]
    have only : (∀ w, ¬TDen Nd Tp (.map (rmM X)) w) → (∃ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true) →
        MOnlyT Nd Tp X := by
      rintro h₁ ⟨w, hw⟩
      refine ⟨fun v hv => Classical.byContradiction fun ne => h₁ v ((sR v).mpr ⟨hv, ne⟩), ?_⟩
      obtain ⟨fs, hfs⟩ := fin_up sp' up tr subB ob.none hKB opsB dopsB w [b] (by simpa using fb)
      refine ⟨gwMp fs, ?_⟩
      have hn : (gptW Tp Nd nodeExp (gwMp fs)).1.1 = "map" := by rw [gptW_mp]
      rw [TDen, gdw_map_iff sp'.gc, hn, hb, hfs b (by simp)]
      exact hw
    have key : Elixir.Module.Types.Descr.«descr_key?/2» (.map X) (.atom "map") = .ok (.atom "true") := by
      simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, hb, Term.true]
    have mo : Elixir.Module.Types.Descr.«map_only?/1» (D (k + 10)) (.map X) =
        .ok (boolAtom (bp (∀ w, ¬TDen Nd Tp (.map (rmM X)) w))) := by
      simp only [Elixir.Module.Types.Descr.«map_only?/1», Erlang.maps.«remove/2», Lynx.Except.ok_bind,
        equalExact_eq_decide]
      exact rE
    by_cases restE : ∀ w, ¬TDen Nd Tp (.map (rmM X)) w
    · rw [bp_true.mpr restE] at mo
      cases hs : Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 10)) (.map X)
          (splitT (A.map Term.atom) (.atom "nil") (([] : List String).map Term.atom)) (keepOp v keep) (.atom "true")
          (.atom "true") with
      | error e =>
        simp only [List.map_nil] at hs
        simp [key, mo, hs, Lynx.Except.andAlso] at run
      | ok res =>
        have hs' := hs
        simp only [List.map_nil] at hs'
        rcases atoms_static_errKU ob' mz obT' mono sub fT fN opsA inB cv esem jops jsem (n := k + 4) (by omega) hv vne
            keep A hb fb lk (hlk b hb) (hMo b hb) res hs with
          rfl | ⟨T, Y, f, rfl, ne, hf⟩
        · left
          simp [key, mo, hs', Lynx.Except.andAlso,
            Erlang.program.«Elixir.Module.Types.Descr:-map_update_unchecked/4-fun-0-/1».pure,
            Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»] at run
          exact run.symm
        · right
          refine ⟨b, only restE ne, rfl, T, Y, f, ?_, hf⟩
          cases f
          · simp [key, mo, hs', Lynx.Except.andAlso, boolAtom] at run
            exact Or.inr ⟨rfl, run.symm⟩
          · simp [key, mo, hs', Lynx.Except.andAlso, boolAtom] at run
            exact Or.inl ⟨rfl, run.symm⟩
    · rw [bp_false.mpr restE] at mo
      left
      simp [key, mo, Lynx.Except.andAlso, boolAtom,
        Erlang.program.«Elixir.Module.Types.Descr:-map_update_unchecked/4-fun-0-/1».pure,
        Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»] at run
      exact run.symm

omit mono ops lift obT fT fN in
/-- `has_key/1` of an atom is an open map literal, and a static map type of a group holding only maps is a subtype of
it exactly when none of its maps lacks the key. -/
theorem g_has_keyKU {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X)) (only : MOnlyT Nd Tp X) {b : Term}
    (hb : mapLookup X (.atom "map") = some b) (a : String) {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + 7 ≤ m) :
    ∃ O, Elixir.STTDescrProofsTest.«has_key/1» (D (m + 1)) (.atom a) = .ok O ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D (m + 1)) (.map X) O =
        .ok (boolAtom (bp (¬∃ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true ∧ w (.atom a) = none))) := by
  have tyX : Ty (.map X) := sub (inF hX)
  obtain ⟨k, rom, keyk⟩ := open_map_runU a (show Static (.atom "term") from Or.inl rfl)
  have sl := fieldsV_req1 (a := a) sp.gc.ops.term
  have flf := mleaf_field (Or.inl rfl) sl keyk
  have tO : Tp (.map [(.atom "map", .tuple #[.integer k, .atom "open",
      fieldsTerm [(.atom a, .tuple #[.atom "term", .atom "false"])]])]) := mapC ⟨_, rfl, descrC_single_map flf⟩
  have opsT := sp.gc.ops.mono (show K ≤ K + Kp + 3 by omega)
  have dopsT := (⟨sp.gc.diff⟩ : ElemDiff Ty K).mono (show K ≤ K + Kp + 3 by omega)
  have subB : ∀ {a}, TDA Nd L N n a → Ty a := fun h => sub (inF (tda_mono (Nat.le_succ n) h))
  have fb : MField (TDA Nd L N n) b := fieldC_map ((tda_succ_fields pl.pk.gc.shape hX).fields "map" b hb)
  have fbT : MField Ty b := fb.imp id fun wx => wx.mono fun t ht => MLit.mono (fun _ h => subB h) ht
  have eqB : ∀ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = denMF Ty (TDen Nd Ty) b w := fun w =>
    denMF_subC sp.gc subB (show K + 3 ≤ K + K₀ + 3 by omega) (pl.gc.ops.mono (by omega))
      ((⟨pl.gc.diff⟩ : ElemDiff (TDA Nd L N n) K₀).mono (by omega)) fb w
  have rs := g_sub3T sp' (up tyX) tO (m := m + 1) (by omega)
  rw [← sub2_eq] at rs
  refine ⟨.map [(.atom "map", .tuple #[.integer k, .atom "open",
      fieldsTerm [(.atom a, .tuple #[.atom "term", .atom "false"])]])],
    by simp [Elixir.STTDescrProofsTest.«has_key/1», Elixir.Module.Types.Descr.«term/0», rom m], ?_⟩
  rw [rs]
  congr 3
  apply propext
  constructor
  · rintro hs ⟨w, hw, wa⟩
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
  · intro nl w hw
    have hn := only.1 w hw
    obtain ⟨w', hw'⟩ := pt_up sp' up tr (E := Ty) id sp.gc.ops.none (by omega) opsT dopsT hn
    rw [TDen, gdw_map_iff sp'.gc, hn, hb, hw' b fbT, ← eqB] at hw
    cases wa : w' (.atom a) with
    | none => exact absurd ⟨w', hw, wa⟩ nl
    | some x =>
      refine (single_gdw sp'.gc w).mpr ⟨hn, ?_⟩
      rw [hw' _ flf, denMF_lit sp.gc (Or.inl rfl) sl keyk, msem_req1]
      exact ⟨x, wa, (tyBase sp.gc).den_term x⟩

omit mono ops lift obT fT fN in
/-- `lacking/2` on a static map type of a group holding only maps lists `badkey` for the atoms some map lacks. -/
theorem g_lackingKU {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X)) (only : MOnlyT Nd Tp X) {b : Term}
    (hb : mapLookup X (.atom "map") = some b) (lk : String → Bool)
    (hlk : ∀ a, lk a = Bool.true ↔ ∃ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true ∧ w (.atom a) = none)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + 7 ≤ m) (A : List String) :
    Elixir.STTDescrProofsTest.«lacking/2» (D (m + 1)) (.map X) (Term.list (A.map Term.atom)) =
      .ok (Term.list ((A.filter lk).map fun a => Term.tuple #[.atom "badkey", .atom a])) := by
  induction A with
  | nil => simp [Elixir.STTDescrProofsTest.«lacking/2», Term.list, pure, Except.pure]
  | cons a A ih =>
    obtain ⟨O, rO, sO⟩ := g_has_keyKU pl sp sp' up tr mapC inF sub hX only hb a hm
    rw [Elixir.STTDescrProofsTest.«lacking/2».eq_def]
    simp only [Term.list, List.map] at ih ⊢
    cases h : lk a
    · have nl : ¬∃ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true ∧ w (.atom a) = none := fun e => by
        rw [← hlk] at e; rw [h] at e; cases e
      rw [bp_true.mpr nl] at sO
      simp [rO, sO, ih, h, boolAtom]
    · rw [bp_false.mpr (fun nl => nl ((hlk a).mp h))] at sO
      simp [rO, sO, ih, h, boolAtom, Term.list, pure, Except.pure]

end

end Elixir.STTDescrProofsTest.Nest
