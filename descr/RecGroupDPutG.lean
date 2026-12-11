module

public import Erlang.program
public import RecGroupKeyGrad
public import RecGroupMapFetch

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_put/3` at any static key type on the static map types of a recursive group: the DNF of the map field of the
input is split into lines over the element types of the input, the puts of `map_update_static_dnf/6` run on the
lines over the leveled classes (`MapPutDomain`), and the result is a map type over
the semantic class above the levels. -/

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}
  (ob : OptBase B V den K) (esem : ElemSemS B K V den (fun S => S = [])) (jops : ElemDisj B K)
  (jsem : ElemDisjSem B K V den (fun S => S = []))
include ob esem jops jsem

/-- `map_update_static/5` putting a static value at a split of keys, given the puts of `map_update_static_dnf/6` on
the lines of the map field: `:badmap` when the field is empty, otherwise the puts over the semantic class. -/
theorem dput_update_staticL {s neg : Term} {P : (MW V → Prop) → MW V → Prop}
    (hNa : ∀ N, neg = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) {v : Term}
    {X : List (Term × Term)} {b : Term} (hb : mapLookup X (.atom "map") = some b) (fb : MField B b)
    (hP : ∀ lines : List Term, (∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) → lines ≠ [] →
      fcost lines ≤ sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2 →
      (∀ N, neg = .map N → (∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) ∧ ∃ ks : List String,
        (∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) (.map N) b =
          .ok (Term.list (ks.map Term.atom))) ∧ (∀ s ∈ ks, mapLookup N (.atom s) = none) ∧
        ∀ L ∈ lines, ∀ s, LineNames L s → mapLookup N (.atom s) ≠ none ∨ s ∈ ks) →
      ∃ Y f, (∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) b (Term.list lines) s
          (forceOp v) (.atom "false") (.atom "true") = .ok (.tuple #[.map [], Y, .nil, f])) ∧
        (f = .atom "true" ∨ ∀ w, ¬P (fun u => ∃ L ∈ lines, InMLine den L u) w) ∧
        ((Y = .map [] ∧ ∀ w, ¬P (fun u => ∃ L ∈ lines, InMLine den L u) w) ∨
          ∃ r, Y = .map [(.atom "map", r)] ∧ MField Ty r ∧ ∀ w, denMF Ty den r w = Bool.true ↔
            P (fun u => ∃ L ∈ lines, InMLine den L u) w)) :
    ∃ res, (∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_update_static/5» (D (n + 6)) (.map X) s
        (forceOp v) (.atom "false") (.atom "true") = .ok res) ∧
      ((res = .atom "badmap" ∧ ∀ w, denMF B den b w = Bool.false) ∨
        ∃ Y f, res = .tuple #[.map [], Y, .nil, f] ∧ (∃ w, denMF B den b w = Bool.true) ∧
          (f = .atom "true" ∨ ∀ w, ¬P (fun u => denMF B den b u = Bool.true) w) ∧
          ((Y = .map [] ∧ ∀ w, ¬P (fun u => denMF B den b u = Bool.true) w) ∨
            ∃ r, Y = .map [(.atom "map", r)] ∧ MField Ty r ∧ ∀ w, denMF Ty den r w = Bool.true ↔
              P (fun u => denMF B den b u = Bool.true) w)) := by
  -- For negated sets, the keys outside the set, and the literals of the field naming only those or the set's.
  have negInfo : ∀ N, neg = .map N → ∃ ks : List String,
      (∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) (.map N) b =
        .ok (Term.list (ks.map Term.atom))) ∧ (∀ s ∈ ks, mapLookup N (.atom s) = none) ∧
      ∀ wb : Bdd (MLit B) b, Bdd (fun t => MLit B t ∧ LitIn (fun s => mapLookup N (.atom s) ≠ none ∨ s ∈ ks) t) b := by
    intro N _
    obtain ⟨R, rR0, hR, -⟩ := neg_keys ob N fb
    obtain ⟨ks, rfl⟩ : ∃ ks : List String, R = ks.map Term.atom := by
      clear rR0
      induction R with
      | nil => exact ⟨[], rfl⟩
      | cons r rs ih =>
        obtain ⟨s, rfl, -⟩ := hR r List.mem_cons_self
        obtain ⟨B, rfl⟩ := ih fun x mx => hR x (List.mem_cons_of_mem _ mx)
        exact ⟨s :: B, rfl⟩
    refine ⟨ks, fun n hn => rR0 (n + 5), fun s ms => ?_, fun wb => ?_⟩
    · obtain ⟨s', e, h⟩ := hR _ (List.mem_map_of_mem ms); cases e; exact h
    · obtain ⟨R', rR', -, lits, -⟩ := neg_keys_lits ob N 0 wb
      have e : R' = ks.map Term.atom := list_inj (Except.ok.inj (rR'.symm.trans (rR0 0)))
      subst e
      exact lits.mono fun t ⟨lt, it⟩ => ⟨lt, fun k tag l et s ms => (it k tag l et s ms).imp id (by simp)⟩
  -- The semantics over the field.
  have conv : ∀ {lines : List Term}, (∀ w, denMF B den b w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w) →
      (fun u => ∃ L ∈ lines, InMLine den L u) = (fun u => denMF B den b u = Bool.true) := fun h =>
    funext fun u => propext (h u).symm
  by_cases three : ∃ k x y, b = .tuple #[k, x, y]
  · obtain ⟨k₀, x₀, y₀, e₀⟩ := three
    obtain ⟨k, tag, l, rfl, g, sl⟩ := mfield_three fb e₀
    have sem : ∀ w, denMF B den (.tuple #[.integer k, tag, fieldsTerm l]) w = Bool.true ↔ MSem den tag l w :=
      fun w => denMF_leaf ob sl g w
    obtain ⟨e, run⟩ := init_total ob.mopsE ob.mdopsE jops [] g.plain (fun e me => (sl.1 e me).2) (negs := []) (by simp)
    have run : ∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_line_empty?/4» (D (n + 6)) tag (fieldsTerm l) .nil
        (.map []) = .ok (boolAtom e) := fun n hn => run (n + 6) (by omega)
    cases e
    · have ne : ∃ w, MSem den tag l w := Classical.byContradiction fun none => by
        have := (run (K + 4) (Nat.le_refl _)).symm.trans (init_val ob.mopsE ob.mdopsE esem jops jsem (m := K + 4 + 6) (by omega) rfl g sl
          (negs := []) (by simp) fun w hw => absurd ⟨w, hw⟩ none)
        simp [boolAtom] at this
      obtain ⟨w₀, h₀⟩ := ne
      have hl : ∀ L ∈ [Term.tuple #[tag, fieldsTerm l, Term.list []]], MLine B L ∧ ∃ w, InMLine den L w := by
        intro L mL
        rw [List.mem_singleton] at mL; subst mL
        exact ⟨⟨tag, l, [], rfl, g, sl, by simp⟩, w₀, inMLine_iff.mpr ⟨h₀, fun N mN => by simp at mN⟩⟩
      have inB : ∀ w, denMF B den (.tuple #[.integer k, tag, fieldsTerm l]) w = Bool.true ↔
          ∃ L ∈ [Term.tuple #[tag, fieldsTerm l, Term.list []]], InMLine den L w := fun w => by
        rw [sem]
        simp only [List.mem_singleton, exists_eq_left]
        exact ⟨fun h => inMLine_iff.mpr ⟨h, fun N mN => by simp at mN⟩, fun h => (inMLine_iff.mp h).1⟩
      have hneg : ∀ N, neg = .map N → (∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) ∧ ∃ ks : List String,
          (∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) (.map N)
            (.tuple #[.integer k, tag, fieldsTerm l]) = .ok (Term.list (ks.map Term.atom))) ∧
          (∀ s ∈ ks, mapLookup N (.atom s) = none) ∧ ∀ L ∈ [Term.tuple #[tag, fieldsTerm l, Term.list []]], ∀ s,
            LineNames L s → mapLookup N (.atom s) ≠ none ∨ s ∈ ks := by
        intro N eN
        obtain ⟨ks, hR, hks, litsQ⟩ := negInfo N eN
        have names : ∀ s ∈ keyStrs l, mapLookup N (.atom s) ≠ none ∨ s ∈ ks := by
          rcases fb with ⟨k', e'⟩ | wb
          · intro s ms
            obtain ⟨-, -, e₃⟩ := tuple3_inj e'
            have : l = [] := fieldsTerm_inj (l' := []) e₃
            subst this; simp [keyStrs] at ms
          · exact (Bdd.leaf_iff.mp (litsQ wb)).2 k tag l rfl
        refine ⟨hNa N eN, ks, hR, hks, fun L mL s ⟨tag', l', negs', e', h⟩ => ?_⟩
        rw [List.mem_singleton] at mL; subst mL
        obtain ⟨-, e₂, e₃⟩ := tuple3_inj e'
        rw [← fieldsTerm_inj e₂] at h
        rcases h with h | ⟨N', mN', -⟩
        · exact names s h
        · rw [← list_inj e₃] at mN'; simp at mN'
      obtain ⟨Y, f, rY, hf, hY⟩ := hP _ hl (by simp)
        (by rw [fcost_cons, lineCost_eq]; simp only [fcost, List.map_nil, List.sum_nil, List.length_nil, Nat.pow_zero]; omega)
        hneg
      rw [conv inB] at hY hf
      refine ⟨_, fun n hn => ?_, Or.inr ⟨Y, f, rfl, ⟨w₀, (sem w₀).mpr h₀⟩, hf, hY⟩⟩
      unfold Elixir.Module.Types.Descr.«map_update_static/5»
      simp [getMapKeys_single, hb, Elixir.Module.Types.Descr.«map_leaf_empty?/1»,
        Elixir.Module.Types.Descr.«map_line_empty?/3», run n hn, Lynx.Term.isMember, boolAtom]
      simpa [Term.list] using rY n hn
    · refine ⟨.atom "badmap", fun n hn => ?_, Or.inl ⟨rfl, fun w => ?_⟩⟩
      · unfold Elixir.Module.Types.Descr.«map_update_static/5»
        simp [getMapKeys_single, hb, Elixir.Module.Types.Descr.«map_leaf_empty?/1»,
          Elixir.Module.Types.Descr.«map_line_empty?/3», run n hn, Lynx.Term.isMember, boolAtom]
      · cases h : denMF B den (.tuple #[.integer k, tag, fieldsTerm l]) w
        · rfl
        · obtain ⟨N', mN, -⟩ := init_sound ob.mopsE ob.mdopsE esem.soundS jops (m := K + 4 + 6) (by omega) rfl g sl
            (negs := []) (by simp) (run (K + 4) (Nat.le_refl _)) w ((sem w).mp h)
          simp at mN
  · have wb : Bdd (MLit B) b := by
      rcases fb with ⟨k, rfl⟩ | wb
      · exact absurd ⟨_, _, _, rfl⟩ three
      · exact wb
    obtain ⟨lines, rl, hl, sl⟩ := dnf_neg_map (den := den) ob.mopsE ob.mdopsE esem jops jsem rfl wb
    have inB : ∀ w, denMF B den b w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w := fun w => by
      rw [denMF_bdd wb]; exact sl w
    have hneg : ∀ N, neg = .map N → (∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) ∧ ∃ ks : List String,
        (∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) (.map N) b =
          .ok (Term.list (ks.map Term.atom))) ∧ (∀ s ∈ ks, mapLookup N (.atom s) = none) ∧
        ∀ L ∈ lines, ∀ s, LineNames L s → mapLookup N (.atom s) ≠ none ∨ s ∈ ks := by
      intro N eN
      obtain ⟨ks, hR, hks, litsQ⟩ := negInfo N eN
      obtain ⟨lines', rl', nl'⟩ := dnf_neg_names (den := den) ob.mopsE ob.mdopsE esem jops jsem rfl
        (m := K + 4) (Nat.le_refl _) _ (litsQ wb)
      have e : lines' = lines := list_inj (Except.ok.inj (rl'.symm.trans (rl (K + 4) (Nat.le_refl _))))
      subst e
      exact ⟨hNa N eN, ks, hR, hks, nl'⟩
    cases lines with
    | nil =>
      refine ⟨.atom "badmap", fun n hn => ?_, Or.inl ⟨rfl, fun w => ?_⟩⟩
      · have rl := rl (n + 6) (by omega)
        unfold Elixir.Module.Types.Descr.«map_update_static/5»
        rcases wb.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h', lit, c, u, d, rfl⟩
        · simp [getMapKeys_single, hb, rl, Term.list]
        · simp [getMapKeys_single, hb, rl, Term.list]
        · exact absurd ⟨_, _, _, rfl⟩ three
        · simp [getMapKeys_single, hb, rl, Term.list]
      · cases h : denMF B den b w
        · rfl
        · simpa using (inB w).mp h
    | cons L rest =>
      obtain ⟨Y, f, rY, hf, hY⟩ := hP (L :: rest) hl (by simp)
        (by have := (dnf_neg_map_fcost (den := den) ob.mopsE ob.mdopsE esem jops jsem rfl (m := K + 4) (Nat.le_refl _) wb (rl (K + 4) (Nat.le_refl _))).1; omega)
        hneg
      rw [conv inB] at hY hf
      obtain ⟨w₀, h₀⟩ := (hl L List.mem_cons_self).2
      refine ⟨_, fun n hn => ?_, Or.inr ⟨Y, f, rfl, ⟨w₀, (inB w₀).mpr ⟨L, List.mem_cons_self, h₀⟩⟩, hf, hY⟩⟩
      have rl := rl (n + 6) (by omega)
      have rY := rY n hn
      unfold Elixir.Module.Types.Descr.«map_update_static/5»
      rcases wb.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h', lit, c, u, d, rfl⟩
      · simpa [getMapKeys_single, hb, rl, Term.list] using rY
      · simpa [getMapKeys_single, hb, rl, Term.list] using rY
      · exact absurd ⟨_, _, _, rfl⟩ three
      · simpa [getMapKeys_single, hb, rl, Term.list] using rY

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_put/3` at any static key type on the static map types of a recursive group, given the puts on the lines of
the map field (`g_dput_map`, from `dput_update_staticL`). -/

/-- The result of a put: no maps, or a map field over `Ty` holding the maps of a set. -/
def DPut {V : Type} (Ty : Term → Prop) (den : Term → V → Prop) (P : MW V → Prop) (Y : Term) : Prop :=
  (Y = .map [] ∧ ∀ w, ¬P w) ∨ ∃ r, Y = .map [(.atom "map", r)] ∧ MField Ty r ∧ ∀ w, denMF Ty den r w = Bool.true ↔ P w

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

omit mono in
/-- `map_update_unchecked/4` forcing a static value at a split of keys of a static map type of a group: `:badmap` on
types not only of maps, otherwise the puts on its map field over `Ty`, or an error holding no map. -/
theorem g_dput_map {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sD : mapLookup X (.atom "dynamic") = none) {s neg v : Term} {P : (MW GW → Prop) → MW GW → Prop}
    (hNa : ∀ N', neg = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    (hP : ∀ b, mapLookup X (.atom "map") = some b → MField (TDA Nd L N n) b →
      ∀ lines : List Term,
      (∀ Ln ∈ lines, MLine (TDA Nd L N n) Ln ∧ ∃ w, InMLine (TDen Nd Ty) Ln w) → lines ≠ [] →
      fcost lines ≤ sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2 →
      (∀ N', neg = .map N' → (∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s) ∧ ∃ ks : List String,
        (∀ n', K₀ + K₀ + 3 + Kp + Kl + K + Kb + 4 ≤ n' → Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n' + 6)) (.map N') b =
          .ok (Term.list (ks.map Term.atom))) ∧ (∀ s ∈ ks, mapLookup N' (.atom s) = none) ∧
        ∀ Ln ∈ lines, ∀ s, LineNames Ln s → mapLookup N' (.atom s) ≠ none ∨ s ∈ ks) →
      ∃ Y f, (∀ n', K₀ + K₀ + 3 + Kp + Kl + K + Kb + 4 ≤ n' → Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n' + 6)) b (Term.list lines) s (forceOp v)
          (.atom "false") (.atom "true") = .ok (.tuple #[.map [], Y, .nil, f])) ∧
        (f = .atom "true" ∨ ∀ w, ¬P (fun u => ∃ Ln ∈ lines, InMLine (TDen Nd Ty) Ln u) w) ∧
        ((Y = .map [] ∧ ∀ w, ¬P (fun u => ∃ Ln ∈ lines, InMLine (TDen Nd Ty) Ln u) w) ∨
          ∃ r, Y = .map [(.atom "map", r)] ∧ MField Ty r ∧ ∀ w, denMF Ty (TDen Nd Ty) r w = Bool.true ↔
            P (fun u => ∃ Ln ∈ lines, InMLine (TDen Nd Ty) Ln u) w))
 :
    ∃ res, (∀ m, K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m →
      Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s (forceOp v) (.atom "false") = .ok res) ∧
      ((res = .atom "badmap" ∧ ¬MOnlyT Nd Tp X) ∨
        ∃ Y b, (res = .tuple #[.map [], Y, .nil] ∨ (∃ er, res = .tuple #[.atom "error", er]) ∧ Y = .map []) ∧
          MOnlyT Nd Tp X ∧ mapLookup X (.atom "map") = some b ∧ MField (TDA Nd L N n) b ∧
          DPut Ty (TDen Nd Ty) (P (fun u => denMF Ty (TDen Nd Ty) b u = Bool.true)) Y) := by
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
  have bad : ∀ k r, Lynx.Dispatcher.pure (D (k + 10))
      (.function false "Elixir.Module.Types.Descr" "-map_update_unchecked/4-fun-0-" 1 #[]) #[r] =
        Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1» r := fun k r => by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_unchecked/4-fun-0-/1».pure]
  cases hb : mapLookup X (.atom "map") with
  | none =>
    refine ⟨.atom "badmap", fun m hm => ?_, Or.inl ⟨rfl, fun ⟨h₁, w, hw⟩ => ?_⟩⟩
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 10 := ⟨m - 10, by omega⟩
      rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def]
      simp only [Erlang.maps.«take/2», sD]
      simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, hb, Lynx.Except.andAlso,
        bad k, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»]
    · have hn := h₁ w hw
      rw [TDen, gdw_map_iff sp'.gc, hn, hb, dn_none] at hw
      cases hw
  | some b =>
    have fb : MField (TDA Nd L N n) b := fieldC_map (sX.fields "map" b hb)
    have hR : TDA Nd L N (n + 1) (.map (rmM X)) := tda_map (descrC_rmM sX) (hashD_rmM (tda_hashD hX))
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
    have mo : ∀ k, K₀ + K₀ + 3 + Kp + Kl + K + Kb ≤ k → Elixir.Module.Types.Descr.«map_only?/1» (D (k + 10)) (.map X) =
        .ok (boolAtom (bp (∀ w, ¬TDen Nd Tp (.map (rmM X)) w))) := fun k hk => by
      simp only [Elixir.Module.Types.Descr.«map_only?/1», Erlang.maps.«remove/2», Lynx.Except.ok_bind,
        equalExact_eq_decide]
      exact g_empty1T sp' (up (sub (inF hR))) (m := k + 10) (by omega)
    by_cases restE : ∀ w, ¬TDen Nd Tp (.map (rmM X)) w
    · simp only [bp_true.mpr restE] at mo
      have cvb : (fun u => denMF (TDA Nd L N n) (TDen Nd Ty) b u = Bool.true) =
          (fun u => denMF Ty (TDen Nd Ty) b u = Bool.true) := funext fun u => by rw [cv fb u]
      obtain ⟨res, run, ⟨rfl, emp⟩ | ⟨Y, f, rfl, ⟨w₀, hw₀⟩, hf, hY⟩⟩ := dput_update_staticL ob' esem jops jsem (Ty := Ty)
        (P := P) hNa (v := v) hb fb (hP b hb fb)
      · refine ⟨.atom "badmap", fun m hm => ?_, Or.inl ⟨rfl, fun h => ?_⟩⟩
        · obtain ⟨k, rfl⟩ : ∃ k, m = k + 10 := ⟨m - 10, by omega⟩
          rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def]
          simp only [Erlang.maps.«take/2», sD]
          simp [key, mo k (by omega), run (k + 4) (by omega), Lynx.Except.andAlso, bad k,
            Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»]
        · obtain ⟨-, w, hw⟩ := only.mp h
          rw [emp w] at hw; cases hw
      rw [cvb] at hf hY
      have mOnly := only.mpr ⟨restE, w₀, hw₀⟩
      by_cases fe : f = .atom "false" ∨ f = .atom "nil"
      · have emp : ∀ w, ¬P (fun u => denMF Ty (TDen Nd Ty) b u = Bool.true) w := by
          rcases hf with rfl | h
          · rcases fe with h | h <;> simp at h
          · exact h
        refine ⟨.tuple #[.atom "error", .nil], fun m hm => ?_, Or.inr ⟨.map [], b, Or.inr ⟨⟨_, rfl⟩, rfl⟩, mOnly, rfl, fb,
          Or.inl ⟨rfl, emp⟩⟩⟩
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 10 := ⟨m - 10, by omega⟩
        rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def]
        simp only [Erlang.maps.«take/2», sD]
        rcases fe with rfl | rfl <;>
          simp [key, mo k (by omega), run (k + 4) (by omega), Lynx.Except.andAlso, Lynx.Term.isMember]
      · have fe' := not_or.mp fe
        have fm : Lynx.Term.isMember f [.atom "false", .atom "nil"] = .atom "false" := by
          simp [Lynx.Term.isMember, compareExact_eq_atom, fe'.1, fe'.2]
        exact ⟨_, fun m hm => by
          obtain ⟨k, rfl⟩ : ∃ k, m = k + 10 := ⟨m - 10, by omega⟩
          rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def]
          simp only [Erlang.maps.«take/2», sD]
          simp [key, mo k (by omega), run (k + 4) (by omega), Lynx.Except.andAlso, fm], Or.inr ⟨Y, b, Or.inl rfl, mOnly, rfl, fb, hY⟩⟩
    · simp only [bp_false.mpr restE] at mo
      refine ⟨.atom "badmap", fun m hm => ?_, Or.inl ⟨rfl, fun h => restE (only.mp h).1⟩⟩
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 10 := ⟨m - 10, by omega⟩
      rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def]
      simp only [Erlang.maps.«take/2», sD]
      simp [key, mo k (by omega), Lynx.Except.andAlso, bad k, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1», boolAtom]


omit mono in
/-- `map_put/3` forcing a static value at a static key type split into `rs`, `neg` and `ds`, on a static map type of
a group: `:badmap` on types not only of maps, otherwise the puts on its map field over `Ty`. -/
theorem g_dput {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sD : mapLookup X (.atom "dynamic") = none) {key v : Term} {rs : List Term} {neg : Term} {ds : List Term}
    {P : (MW GW → Prop) → MW GW → Prop}
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    (hNa : ∀ N', neg = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    (hP : ∀ b, mapLookup X (.atom "map") = some b → MField (TDA Nd L N n) b →
      ∀ lines : List Term,
      (∀ Ln ∈ lines, MLine (TDA Nd L N n) Ln ∧ ∃ w, InMLine (TDen Nd Ty) Ln w) → lines ≠ [] →
      fcost lines ≤ sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2 →
      (∀ N', neg = .map N' → (∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s) ∧ ∃ ks : List String,
        (∀ n', K₀ + K₀ + 3 + Kp + Kl + K + Kb + 4 ≤ n' → Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n' + 6)) (.map N') b =
          .ok (Term.list (ks.map Term.atom))) ∧ (∀ s ∈ ks, mapLookup N' (.atom s) = none) ∧
        ∀ Ln ∈ lines, ∀ s, LineNames Ln s → mapLookup N' (.atom s) ≠ none ∨ s ∈ ks) →
      ∃ Y f, (∀ n', K₀ + K₀ + 3 + Kp + Kl + K + Kb + 4 ≤ n' → Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n' + 6)) b (Term.list lines) (splitT rs neg ds)
          (forceOp v) (.atom "false") (.atom "true") = .ok (.tuple #[.map [], Y, .nil, f])) ∧
        (f = .atom "true" ∨ ∀ w, ¬P (fun u => ∃ Ln ∈ lines, InMLine (TDen Nd Ty) Ln u) w) ∧
        ((Y = .map [] ∧ ∀ w, ¬P (fun u => ∃ Ln ∈ lines, InMLine (TDen Nd Ty) Ln u) w) ∨
          ∃ r, Y = .map [(.atom "map", r)] ∧ MField Ty r ∧ ∀ w, denMF Ty (TDen Nd Ty) r w = Bool.true ↔
            P (fun u => ∃ Ln ∈ lines, InMLine (TDen Nd Ty) Ln u) w))
    {B : Nat} (hB : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ B)
    (hk : ∀ m, B ≤ m → Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key = .ok (splitT rs neg ds)) :
    ∃ res, (∀ m, B ≤ m → Elixir.Module.Types.Descr.«map_put/3» (D m) (.map X) key v = .ok res) ∧
      ((res = .atom "badmap" ∧ ¬MOnlyT Nd Tp X) ∨
        ∃ Y b, res = .tuple #[.atom "ok", Y] ∧ MOnlyT Nd Tp X ∧ mapLookup X (.atom "map") = some b ∧
          MField (TDA Nd L N n) b ∧ DPut Ty (TDen Nd Ty) (P (fun u => denMF Ty (TDen Nd Ty) b u = Bool.true)) Y) := by
  have shared : ∀ m, B ≤ m → Elixir.Module.Types.Descr.«map_put/3» (D m) (.map X) key v =
      (do
        let r ← Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) (splitT rs neg ds)
          (forceOp v) (.atom "false")
        match r with
        | .tuple ⟨[_, d, _]⟩ => pure (.tuple #[.atom "ok", d])
        | .tuple ⟨[.atom "error", _]⟩ => pure (.tuple #[.atom "ok", .map []])
        | .atom "badmap" => pure (.atom "badmap")
        | x => .error (.error (.tuple #[.atom "case_clause", x]))) := by
    intro m hm
    have hk := hk m hm
    unfold Elixir.Module.Types.Descr.«map_put/3» Elixir.Module.Types.Descr.«map_put_shared/3»
    rcases sv with rfl | ⟨Z, rfl, sZ⟩
    · simp [hk]
      rfl
    · simp [hk, getMapKeys_single, sZ]
      rfl
  obtain ⟨res, run, ⟨rfl, h⟩ | ⟨Y, b, hr, h⟩⟩ :=
    g_dput_map pl sp sp' up tr mapC inF sub ops lift obT hX sD (v := v) hNa hP
  · exact ⟨_, fun m hm => by rw [shared m hm, run m (by omega)]; rfl, Or.inl ⟨rfl, h⟩⟩
  · rcases hr with rfl | ⟨⟨er, rfl⟩, rfl⟩
    · exact ⟨_, fun m hm => by rw [shared m hm, run m (by omega)]; rfl, Or.inr ⟨Y, b, rfl, h⟩⟩
    · exact ⟨_, fun m hm => by rw [shared m hm, run m (by omega)]; rfl, Or.inr ⟨.map [], b, rfl, h⟩⟩

end

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty Tp : Term → Prop} {K Kp : Nat}
  (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  (mapC : ∀ {x}, MapC Fn Ty x → Tp x)
include sp sp' up tr mapC

omit sp' tr in
/-- The result of a put is a type of the class one up. -/
theorem dput_tp {P : MW GW → Prop} {Y : Term} (h : DPut Ty (TDen Nd Ty) P Y) : Tp Y := by
  rcases h with ⟨rfl, -⟩ | ⟨r, rfl, fr, -⟩
  · exact up sp.gc.ops.none
  · exact mapC ⟨_, rfl, descrC_single_map fr⟩

omit mapC in
/-- The values of the result of a put, in the class one up, are the maps over `Ty` its map field holds. -/
theorem dput_den {P : MW GW → Prop} {Y : Term} (h : DPut Ty (TDen Nd Ty) P Y) (w : GW) :
    TDen Nd Tp Y w → (gptW Tp Nd nodeExp w).1.1 = "map" ∧ ∃ w' : MW GW, (∀ x, MField Ty x →
      dn "map" (some x) (gptW Tp Nd nodeExp w).1.2 = denMF Ty (TDen Nd Ty) x w') ∧ P w' := by
  intro hw
  rcases h with ⟨rfl, -⟩ | ⟨r, rfl, fr, sr⟩
  · rw [TDen, gdw_map_iff sp'.gc] at hw
    simp [mapLookup, dn_none] at hw
  · obtain ⟨hn, hd⟩ := (single_gdw sp'.gc w).mp hw
    obtain ⟨w', hw'⟩ := pt_up sp' up tr (E := Ty) id sp.gc.ops.none (show Kp + 3 ≤ K + Kp + 3 by omega)
      (sp.gc.ops.mono (by omega)) ((⟨sp.gc.diff⟩ : ElemDiff Ty K).mono (by omega)) hn
    rw [hw' r fr] at hd
    exact ⟨hn, w', hw', (sr w').mp hd⟩

omit sp up tr mapC in
/-- The maps over `Ty` a put holds are in its result. -/
theorem dput_mem {P : MW GW → Prop} {Y : Term} (h : DPut Ty (TDen Nd Ty) P Y) {w : GW}
    {w' : MW GW} (hn : (gptW Tp Nd nodeExp w).1.1 = "map")
    (hw' : ∀ x, MField Ty x → dn "map" (some x) (gptW Tp Nd nodeExp w).1.2 = denMF Ty (TDen Nd Ty) x w')
    (hp : P w') : TDen Nd Tp Y w := by
  rcases h with ⟨rfl, emp⟩ | ⟨r, rfl, fr, sr⟩
  · exact absurd hp (emp w')
  · refine (single_gdw sp'.gc w).mpr ⟨hn, ?_⟩
    rw [hw' r fr]
    exact (sr w').mpr hp

end

/-! The keys a static key type of a group selects, by its values. -/

/-- The keys a key type selects: the atoms it holds, and the kinds of its values. -/
def GKeyD (Nd L : List Term) (N d : Nat) (key : Term) : MKey → Prop
  | .atom s => GDen Nd L N d key ⟨.atm (.atom s), wf_atm _⟩
  | .dom k _ => ∃ w, GDen Nd L N d key w ∧ gvKindKG w.1 = domKind k

theorem gkeyD_mono {Nd L : List Term} {N d : Nat} {k₁ k₂ : Term}
    (h : ∀ w, GDen Nd L N d k₁ w → GDen Nd L N d k₂ w) {κ : MKey} (hk : GKeyD Nd L N d k₁ κ) :
    GKeyD Nd L N d k₂ κ := by
  cases κ with
  | atom s => exact h _ hk
  | dom k i => obtain ⟨w, hw, e⟩ := hk; exact ⟨w, h w hw, e⟩

section
variable {Nd L : List Term} {N d K : Nat} (pk : GPkg Nd L N (d + 1) K)
include pk

/-- `map_split_keys_and_domains/1` on a static key type of a group whose atom sets hold atoms: a split selecting the
keys of the type, the same at every call depth. -/
theorem g_key_splitD {key : Term} (tk : TDA Nd L N (d + 1) key)
    (st : key = .atom "term" ∨ ∃ Y, key = .map Y ∧ mapLookup Y (.atom "dynamic") = none)
    (hA : ∀ Y, key = .map Y → ∀ tag S, mapLookup Y (.atom "atom") = some (.tuple #[.atom tag, .map S]) →
      (tag = "union" ∨ tag = "negation") → ASet S) :
    ∃ rs neg ds, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D (m + 1)) key =
        .ok (splitT rs neg ds)) ∧ SplitOk rs neg ds ∧ (∀ N', neg = .map N' → rs = []) ∧
      (∀ N', neg = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s) ∧
      ∀ κ, SplitKey rs neg ds κ ↔ GKeyD Nd L N (d + 1) key κ := by
  have kp : ∀ {Y : List (Term × Term)} {κ : MKey}, KPuKG Nd L N (d + 1) Y κ ↔ GKeyD Nd L N (d + 1) (.map Y) κ := by
    intro Y κ
    cases κ with
    | atom s => exact (gden_atmKG pk (.atom s)).symm
    | dom k i => exact Iff.rfl
  rcases st with rfl | ⟨Y, rfl, sD⟩
  · obtain ⟨T, rs, neg, ds, term, run, ok, nr, nn, sk⟩ := split_termKG pk
    obtain ⟨T', term', -, tA, -, -⟩ := unfolded_term_fields
    rw [term] at term'
    cases term'
    have all : ∀ w, GDen Nd L N (d + 1) (.map T) w ↔ GDen Nd L N (d + 1) (.atom "term") w := fun w =>
      ⟨fun _ => (tyBase pk.gc).den_term _, fun _ => (gdw_unfolded_term pk.gc term w).1⟩
    refine ⟨rs, neg, ds, run, ok, nr, fun N' e => ?_, fun κ => (sk κ).trans (kp.trans ?_)⟩
    · have := nn N' e
      rw [tA] at this
      cases this
      intro e me; rw [Lynx.Term.mapEntries_nil] at me; cases me
    · cases κ with
      | atom s => exact all _
      | dom k i => exact ⟨fun ⟨w, hw, e⟩ => ⟨w, (all w).mp hw, e⟩, fun ⟨w, hw, e⟩ => ⟨w, (all w).mpr hw, e⟩⟩
  · obtain ⟨rs, neg, ds, run, ok, nr, nn, sk⟩ := split_mapKG pk tk sD
      (fun S h q hq => aset_atom (hA Y rfl "union" S h (Or.inl rfl)) hq)
    refine ⟨rs, neg, ds, run, ok, nr, fun N' e x mx => ?_, fun κ => (sk κ).trans kp⟩
    exact (hA Y rfl "negation" N' (nn N' e) (Or.inr rfl) x mx).1

end

end Elixir.STTDescrProofsTest.Nest
