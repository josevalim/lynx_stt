module

public import Erlang.program
public import RecGroupUpdOldK

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Whether `map_update/5` finds the keys it updates at any static key type of a static map type of a recursive
group, and the domains it reports missing (the phase-1 `upd_found`, `named_flag`, `any_named_sem`, `dnf_flag`,
`dnf_flag_sem`, `flag_static`, `flag_update` over leveled classes). -/

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S) (inB : ∀ {a}, B a → F 0 a)
include obT mono sub fT fN ops inB

end

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4))
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S) (inB : ∀ {a}, B a → F 0 a)
  (cv : ∀ {x}, MField B x → ∀ w, denMF B den x w = denMF Ty den x w)
include ob mz obT mono sub fT fN ops inB cv

omit cv fT fN in
/-- `dnf_flag` on the lines of a map field: the missing domains other than atoms are the kinds no map holds, and with
no named atoms, except when forcing, it finds a key exactly when some map holds a value at a key of the split. -/
theorem dnf_flag_semUG {n : Nat} (hn : K + 4 ≤ n) (fld : Term) {md : String} (hmd : Mode md)
    (hkL : ∀ lines : List Term, (∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) → 2 * fcost lines ≤ M →
      ∀ (bd : Bool) a,
      ∃ (ba : List Term) (Fo : Term), Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 5))
        (Term.list lines) (.atom a) (.tuple #[.tuple #[.atom "constant", fld], .atom md]) (boolAtom bd) (.atom "true") =
        .ok (.tuple #[Term.list ba, Fo]) ∧ FieldValue (F (fcost lines)) Fo ∧ ∀ o, FieldSem den Fo o ↔ ∃ L ∈ lines, LongM den L a o)
    {b : Term} (fb : MField B b) (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w)
    (sl : ∀ w, denMF B den b w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w) {rk Ds : List String}
    {neg : Term} (ok : SplitOk (rk.map Term.atom) neg (Ds.map Term.atom)) (nr : ∀ N, neg = .map N → rk = [])
    (hM : ∀ R : List Term, (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b =
      .ok (Term.list R)) → 2 * fcost lines + Ds.length + rk.length + R.length ≤ M) (r : Term)
    (h : Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) b (Term.list lines)
      (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (.tuple #[.tuple #[.atom "constant", fld], .atom md])
      (.atom "true") (.atom "true") = .ok r) :
    ∃ (T Y : Term) (extra mis : List Term) (f : Bool), r = .tuple #[T, Y, Term.list (extra ++ mis.map bdErr), boolAtom f] ∧
      (∀ e ∈ extra, ∃ a, e = .tuple #[.atom "badkey", .atom a]) ∧ (∀ d ∈ mis, ∃ s ∈ Ds, d = .atom s) ∧
      (∀ s ∈ Ds, s ≠ "atom" → (.atom s ∈ mis ↔ ¬∃ w, denMF B den b w = Bool.true ∧ HasKind w s)) ∧
      (md ≠ "force" → rk = [] → (f = Bool.true ↔ ∃ x w, denMF B den b w = Bool.true ∧
        ∃ κ, SplitKey (rk.map Term.atom) neg (Ds.map Term.atom) κ ∧ w κ = some x)) := by
  have hDs : ∀ s ∈ Ds, s ∈ domainKinds := fun s ms => by
    obtain ⟨s', ms', e⟩ := ok.hds _ (List.mem_map_of_mem ms); cases e; exact ms'
  obtain ⟨R, rR, hR, swR⟩ := neg_keys_split ob fb ok
  have hMR := hM R rR
  obtain ⟨R', rfl⟩ := atoms_of fun r mr => let ⟨s, e, _⟩ := hR r mr; ⟨s, e⟩
  have hRk : R' = [] ∨ rk = [] := by
    cases R' with
    | nil => exact Or.inl rfl
    | cons r rs =>
      obtain ⟨s, -, N, eN, -⟩ := hR _ List.mem_cons_self
      exact Or.inr (nr N eN)
  obtain ⟨T, Y, extra, mis, f, rfl, hx, hmis, hf, -⟩ := dnf_flag ob mz obT mono inB sub (fun S i hi => (ops S i hi).toU)
    (fun hi hj c d => obT.resp (sub hi) (sub hj) c d) hn fld hmd Bool.true b lines hl (cl := fcost lines) (Nat.le_refl _)
    (len_le_fcost fun L mL => (hl L mL).1) rk neg Ds hDs R' (rR (n + 5)) hRk
    (by simp at hMR; omega) (hkL lines hl (by simp at hMR; omega)) r h
  have heldE : ∀ s ∈ Ds, s ≠ "atom" → ((∃ L ∈ lines, ∃ x, LineTag den L s x) ↔
      ∃ w, denMF B den b w = Bool.true ∧ HasKind w s) := fun s ms sa => by
    rw [← kind_held_ne ob hl (hDs s ms) sa]
    exact ⟨fun h => let ⟨u, hu, hk⟩ := h.2 sa; ⟨u, (sl u).mpr hu, hk⟩,
      fun ⟨u, hu, hk⟩ => ⟨fun e => absurd e sa, fun _ => ⟨u, (sl u).mp hu, hk⟩⟩⟩
  refine ⟨T, Y, extra, mis, f, rfl, hx, fun d md' => ?_, fun s ms sa => ?_, fun nf rk0 => ?_⟩
  · obtain ⟨s, ms, e, -⟩ := (hmis d).mp md'; exact ⟨s, ms, e⟩
  · rw [hmis, ← heldE s ms sa]
    constructor
    · rintro ⟨s', ms', e, h⟩; cases e; exact h
    · intro h; exact ⟨s, ms, rfl, h⟩
  · subst rk0
    rw [hf nf]
    have atomR : ∀ a ∈ R', "atom" ∈ Ds := fun a ma => by
      obtain ⟨s, -, N, eN, -⟩ := hR _ (List.mem_map_of_mem ma)
      obtain ⟨s', ms', e⟩ := List.mem_map.mp (ok.hatom.mpr ⟨N, eN⟩)
      cases e; exact ms'
    have pe := fun x => pieces_sem ob lines hl sl ok hR swR x
    simp only [List.map_nil, List.nil_append, List.not_mem_nil, false_and, exists_false, false_or] at pe ⊢
    constructor
    · rintro (⟨s, ms, L, mL, x, hx'⟩ | ⟨-, a, ma, L, mL, x, hx'⟩ | ⟨a, ma, ⟨L, mL, x, hx'⟩, -⟩)
      · exact ⟨x, (pe x).mp (Or.inr ⟨s, List.mem_map_of_mem ms, L, mL, hx'⟩)⟩
      · exact ⟨x, (pe x).mp (Or.inl ⟨a, List.mem_map_of_mem ma, L, mL, hx'⟩)⟩
      · exact ⟨x, (pe x).mp (Or.inl ⟨a, List.mem_map_of_mem ma, L, mL, hx'⟩)⟩
    · rintro ⟨x, hw⟩
      rcases (pe x).mpr hw with ⟨a, ma, L, mL, hx'⟩ | ⟨s, ms, L, mL, hx'⟩
      · obtain ⟨a', ma', e⟩ := List.mem_map.mp ma
        injection e with e; subst e
        exact Or.inr (Or.inl ⟨atomR a' ma', a', ma', L, mL, x, hx'⟩)
      · obtain ⟨s', ms', e⟩ := List.mem_map.mp ms
        injection e with e; subst e
        exact Or.inl ⟨s', ms', L, mL, x, hx'⟩

omit cv fT fN in
/-- `map_update_static/5` for a constant at a split of static keys, asking for the old values: `:badmap`, or the
errors and found flag `dnf_flag_sem` gives. -/
theorem flag_staticUG (esem : ElemSemS B K V den (fun S => S = [])) (jops : ElemDisj B K)
    (jsem : ElemDisjSem B K V den (fun S => S = [])) {n : Nat} (hn : K + 4 ≤ n) (fld : Term) {md : String} (hmd : Mode md)
    (hkL : ∀ lines : List Term, (∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) → 2 * fcost lines ≤ M →
      ∀ (bd : Bool) a,
      ∃ (ba : List Term) (Fo : Term), Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 5))
        (Term.list lines) (.atom a) (.tuple #[.tuple #[.atom "constant", fld], .atom md]) (boolAtom bd) (.atom "true") =
        .ok (.tuple #[Term.list ba, Fo]) ∧ FieldValue (F (fcost lines)) Fo ∧ ∀ o, FieldSem den Fo o ↔ ∃ L ∈ lines, LongM den L a o)
    {rk Ds : List String} {neg : Term}
    (ok : SplitOk (rk.map Term.atom) neg (Ds.map Term.atom)) (nr : ∀ N, neg = .map N → rk = [])
    {X : List (Term × Term)} {b : Term} (hb : mapLookup X (.atom "map") = some b) (fb : MField B b)
    (hM : ∀ R : List Term, (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b =
      .ok (Term.list R)) → 2 * (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) + Ds.length + rk.length + R.length ≤ M)
    (res : Term)
    (run : Elixir.Module.Types.Descr.«map_update_static/5» (D (n + 6)) (.map X)
      (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (.tuple #[.tuple #[.atom "constant", fld], .atom md]) (.atom "true") (.atom "true") = .ok res) :
    res = .atom "badmap" ∨ ∃ (T Y : Term) (extra mis : List Term) (f : Bool),
      res = .tuple #[T, Y, Term.list (extra ++ mis.map bdErr), boolAtom f] ∧ (∃ w, denMF B den b w = Bool.true) ∧
      (∀ e ∈ extra, ∃ a, e = .tuple #[.atom "badkey", .atom a]) ∧ (∀ d ∈ mis, ∃ s ∈ Ds, d = .atom s) ∧
      (∀ s ∈ Ds, s ≠ "atom" → (.atom s ∈ mis ↔ ¬∃ w, denMF B den b w = Bool.true ∧ HasKind w s)) ∧
      (md ≠ "force" → rk = [] → (f = Bool.true ↔ ∃ x w, denMF B den b w = Bool.true ∧
        ∃ κ, SplitKey (rk.map Term.atom) neg (Ds.map Term.atom) κ ∧ w κ = some x)) := by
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
          (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (.tuple #[.tuple #[.atom "constant", fld], .atom md]) (.atom "true") (.atom "true") =
          Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) (.tuple #[.integer k, tag, fieldsTerm l])
            (Term.list [Term.tuple #[tag, fieldsTerm l, Term.list []]]) (splitT (rk.map Term.atom) neg (Ds.map Term.atom))
            (.tuple #[.tuple #[.atom "constant", fld], .atom md]) (.atom "true") (.atom "true") := by
        unfold Elixir.Module.Types.Descr.«map_update_static/5»
        simp [getMapKeys_single, hb, Elixir.Module.Types.Descr.«map_leaf_empty?/1»,
          Elixir.Module.Types.Descr.«map_line_empty?/3», ri, Lynx.Term.isMember, boolAtom, Term.list]
      rw [unf] at run
      have hc : fcost [Term.tuple #[tag, fieldsTerm l, Term.list []]] ≤
          sizeOf (Term.tuple #[.integer k, tag, fieldsTerm l]) *
            (sizeOf (Term.tuple #[.integer k, tag, fieldsTerm l]) +
              2 ^ sizeOf (Term.tuple #[.integer k, tag, fieldsTerm l]) + 1) + 2 := by
        rw [fcost_cons, lineCost_eq]; simp only [fcost, List.map_nil, List.sum_nil, List.length_nil, Nat.pow_zero]; omega
      obtain ⟨T, Y, extra, mis, f, e, hx, hm, hmk, hf⟩ := dnf_flag_semUG ob mz obT mono sub ops inB hn fld hmd hkL fb _ hl inB' ok nr
        (fun R hR => by have := hM R hR; omega) res run
      exact Or.inr ⟨T, Y, extra, mis, f, e, ⟨w₀, (sem w₀).mpr h₀⟩, hx, hm, hmk, hf⟩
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
          (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (.tuple #[.tuple #[.atom "constant", fld], .atom md]) (.atom "true") (.atom "true") =
          Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) b (Term.list (L :: rest))
            (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (.tuple #[.tuple #[.atom "constant", fld], .atom md]) (.atom "true") (.atom "true") := by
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
      obtain ⟨T, Y, extra, mis, f, e, hx, hm, hmk, hf⟩ := dnf_flag_semUG ob mz obT mono sub ops inB hn fld hmd hkL fb _ hl inB' ok nr
        (fun R hR => by have := hM R hR; omega) res run
      exact Or.inr ⟨T, Y, extra, mis, f, e, ⟨w₀, (inB' w₀).mpr ⟨L, List.mem_cons_self, h₀⟩⟩, hx, hm, hmk, hf⟩

end

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4))
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S) (inB : ∀ {a}, B a → F 0 a)
  (cv : ∀ {x}, MField B x → ∀ w, denMF B den x w = denMF Ty den x w)
include ob mz obT mono sub ops inB cv

/-- `map_update_named_key/5` for `:keep` and `:reject` of a value of `B` with values gives the maps and the old field,
`fcost` levels up. -/
theorem hk_valUG {n : Nat} (hn : K + 4 ≤ n) {v : Term} (hv : B v) (vne : ∃ x, den v x)
    (keep : Bool) (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hc : 2 * fcost lines ≤ M)
    (bd : Bool) (a : String) :
    ∃ (ba : List Term) (Fo : Term), Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 3))
      (Term.list lines) (.atom a) (.tuple #[.tuple #[.atom "constant", .tuple #[v, .atom "false"]], modeT keep])
        (boolAtom bd) (.atom "true") = .ok (.tuple #[Term.list ba, Fo]) ∧ FieldValue (F (fcost lines)) Fo ∧
      ∀ o, FieldSem den Fo o ↔ ∃ L ∈ lines, LongM den L a o := by
  cases bd
  · obtain ⟨Fo, rF, hF, sF⟩ := mdnf_fetch ob mz mono inB (fun i hi => (ops [] i hi).toU)
      (fun hi hj c d => obT.resp (sub hi) (sub hj) c d) a lines hl (by omega)
    have rF := rF n hn
    exact ⟨[], Fo, by simp [Elixir.Module.Types.Descr.«map_update_named_key/5», boolAtom, Lynx.Term.isMember,
      Term.list, rF], hF, sF⟩
  · obtain ⟨ba, Fo, rb, -, -, hF, sF, -⟩ := updk_keep_lines ob mz obT mono inB (fun h => sub (inB h)) sub
      (fun S i hi => (ops S i hi).toU) cv (fun hi hj c d => obT.resp (sub hi) (sub hj) c d) hn a hv vne keep
      lines hl (.atom "true") hc
    exact ⟨ba, Fo, rb, hF, sF⟩

/-- `map_update_named_key/5` forcing a value of `B` gives the maps and the old field, `fcost` levels up. -/
theorem hk_forceUG {n : Nat} (hn : K + 4 ≤ n) {v : Term} (hv : B v)
    (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hc : 2 * fcost lines ≤ M)
    (bd : Bool) (a : String) :
    ∃ (ba : List Term) (Fo : Term), Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 3))
      (Term.list lines) (.atom a) (.tuple #[.tuple #[.atom "constant", .tuple #[v, .atom "false"]], .atom "force"])
        (boolAtom bd) (.atom "true") = .ok (.tuple #[Term.list ba, Fo]) ∧ FieldValue (F (fcost lines)) Fo ∧
      ∀ o, FieldSem den Fo o ↔ ∃ L ∈ lines, LongM den L a o := by
  obtain ⟨Fo, rF, hF, sF⟩ := mdnf_fetch ob mz mono inB (fun i hi => (ops [] i hi).toU)
    (fun hi hj c d => obT.resp (sub hi) (sub hj) c d) a lines hl (by omega)
  have rF := rF n hn
  cases bd
  · exact ⟨[], Fo, by simp [Elixir.Module.Types.Descr.«map_update_named_key/5», boolAtom, Lynx.Term.isMember,
      Term.list, rF], hF, sF⟩
  · obtain ⟨ba, rba, -, -, -⟩ := put_linesLm ob mz obT mono inB (fun h => sub (inB h)) sub
      (fun S i hi => (ops S i hi).toU) cv a hv (Or.inl rfl) (leafPut_put obT a (sub (inB hv))) lines hl (by omega)
    exact ⟨ba, Fo, by simpa [boolAtom] using rba n hn Bool.true Fo fun _ => rF, hF, sF⟩

end

/-! `map_update/5` for a constant at a static key type of a static map type of a group: its errors and found flag. -/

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

/-- The classes of the named keys of an update on a static map type of a group. -/
def HkLUG (Nd L : List Term) (N n : Nat) (Ty : Term → Prop) (F : Nat → Term → Prop) (M k : Nat) (fld : Term)
    (md : String) : Prop :=
  ∀ lines : List Term, (∀ Ln ∈ lines, MLine (TDA Nd L N n) Ln ∧ ∃ w, InMLine (TDen Nd Ty) Ln w) →
    2 * fcost lines ≤ M → ∀ (bd : Bool) a, ∃ (ba : List Term) (Fo : Term),
      Elixir.Module.Types.Descr.«map_update_named_key/5» (D (k + 9)) (Term.list lines) (.atom a)
        (.tuple #[.tuple #[.atom "constant", fld], .atom md]) (boolAtom bd) (.atom "true") =
        .ok (.tuple #[Term.list ba, Fo]) ∧ FieldValue (F (fcost lines)) Fo ∧
      ∀ o, FieldSem (TDen Nd Ty) Fo o ↔ ∃ Ln ∈ lines, LongM (TDen Nd Ty) Ln a o

/-- `map_update/5` for a constant at a static key type, asking for the old values, on a static map type of a group:
`:badmap`, or the errors and found flag `flag_staticUG` gives, an error exactly when nothing is found. -/
theorem g_flag_updateUG {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sD : mapLookup X (.atom "dynamic") = none) {key v : Term} {rk Ds : List String} {neg : Term}
    (ok : SplitOk (rk.map Term.atom) neg (Ds.map Term.atom)) (nr : ∀ N', neg = .map N' → rk = [])
    (fld : Term) {md : String} (hmd : Mode md)
    (hMo : ∀ b R, mapLookup X (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      2 * (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) + Ds.length + rk.length + R.length ≤ M)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m)
    (hupd : Elixir.Module.Types.Descr.«map_update/5» (D m) (.map X) key v (.atom md) (.atom "true") =
      Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X)
        (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (.tuple #[.tuple #[.atom "constant", fld], .atom md])
        (.atom "true"))
    (hkL : ∀ k, k + 10 = m → HkLUG Nd L N n Ty F M k fld md)
    {r : Term} (run : Elixir.Module.Types.Descr.«map_update/5» (D m) (.map X) key v (.atom md) (.atom "true") = .ok r) :
    r = .atom "badmap" ∨ ∃ (er : Term) (extra mis : List Term) (f : Bool) (b : Term), MOnlyT Nd Tp X ∧
      mapLookup X (.atom "map") = some b ∧ er = Term.list (extra ++ mis.map bdErr) ∧
      ((f = Bool.false ∧ r = .tuple #[.atom "error", er]) ∨ (f = Bool.true ∧ ∃ T Y, r = .tuple #[T, Y, er])) ∧
      (∀ e ∈ extra, ∃ a, e = .tuple #[.atom "badkey", .atom a]) ∧ (∀ d ∈ mis, ∃ s ∈ Ds, d = .atom s) ∧
      (∀ s ∈ Ds, s ≠ "atom" → (.atom s ∈ mis ↔
        ¬∃ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true ∧ HasKind w s)) ∧
      (md ≠ "force" → rk = [] → (f = Bool.true ↔ ∃ x w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true ∧
        ∃ κ, SplitKey (rk.map Term.atom) neg (Ds.map Term.atom) κ ∧ w κ = some x)) := by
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
  have opsA : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) S :=
    fun S i hi => (ops S i hi).restrict id id id (by omega)
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 10 := ⟨m - 10, by omega⟩
  rw [hupd] at run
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
    have mo : Elixir.Module.Types.Descr.«map_only?/1» (D (k + 10)) (.map X) =
        .ok (boolAtom (bp (∀ w, ¬TDen Nd Tp (.map (rmM X)) w))) := by
      simp only [Elixir.Module.Types.Descr.«map_only?/1», Erlang.maps.«remove/2», Lynx.Except.ok_bind,
        equalExact_eq_decide]
      exact rE
    by_cases restE : ∀ w, ¬TDen Nd Tp (.map (rmM X)) w
    · rw [bp_true.mpr restE] at mo
      cases hs : Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 10)) (.map X)
          (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (.tuple #[.tuple #[.atom "constant", fld], .atom md])
          (.atom "true") (.atom "true") with
      | error e => simp [key, mo, hs, Lynx.Except.andAlso] at run
      | ok res =>
        rcases flag_staticUG ob' mz obT' mono sub opsA inB esem jops jsem (n := k + 4) (by omega) fld hmd
            (hkL k rfl) ok nr hb fb (fun R hR => hMo b R hb hR) res hs with
          rfl | ⟨T, Y, extra, mis, f, rfl, ⟨w₀, hw₀⟩, hx, hm', hmk, hf⟩
        · left
          simp [key, mo, hs, Lynx.Except.andAlso,
            Erlang.program.«Elixir.Module.Types.Descr:-map_update_unchecked/4-fun-0-/1».pure,
            Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»] at run
          exact run.symm
        · right
          refine ⟨_, extra, mis, f, b, only.mpr ⟨restE, w₀, hw₀⟩, rfl, rfl, ?_, hx, hm', hmk, hf⟩
          cases f
          · left; refine ⟨rfl, ?_⟩
            simp [key, mo, hs, Lynx.Except.andAlso, boolAtom, Lynx.Term.isMember] at run; exact run.symm
          · right; refine ⟨rfl, T, Y, ?_⟩
            simp [key, mo, hs, Lynx.Except.andAlso, boolAtom, Lynx.Term.isMember] at run; exact run.symm
    · rw [bp_false.mpr restE] at mo
      left
      simp [key, mo, Lynx.Except.andAlso, boolAtom,
        Erlang.program.«Elixir.Module.Types.Descr:-map_update_unchecked/4-fun-0-/1».pure,
        Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»] at run
      exact run.symm

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Whether `map_update/5` with `:keep` and `:reject` finds the keys of a key type without named atoms, on the static
types of a recursive group: an error exactly when `map_get/2` selects no value. The key types `unnamed_keys?/2` accepts
split into no required atoms (`g_unnamedUG`), from the atom types `atom/0` and `atom/1` of the group's classes. -/

section
variable {Nd L : List Term} {N : Nat}

/-- `atom/0` is a type of every level of a group. -/
theorem atom0_tdaUG (j : Nat) :
    TDA Nd L N (j + 1) (.map [(.atom "atom", .tuple #[.atom "negation", .map []])]) := by
  refine single_tdaT (j := j) (Or.inr (Or.inl ⟨rfl, ⟨Bool.false, [], rfl, by simp [Lynx.Sets.elements?]⟩, .atom "a",
    by simp [amemV, mapLookup]⟩)) ?_
  refine .tuple _ (fun x mx => ?_) (fun h a b c d e => by simp at e) (fun k x y e => by simp at e)
  simp at mx
  rcases mx with rfl | rfl
  · exact .atom _
  · exact .map _ (fun e me => by simp at me) (fun e me => by simp at me) (fun e me => by simp at me)

/-- `atom/1` on a non-empty list of atoms is a type of every level of a group holding exactly those atoms. -/
theorem atoms_tdaUG (j : Nat) (A : List Term) (ha : ∀ a ∈ A, ∃ s, a = .atom s) (hne : A ≠ []) :
    ∃ Y, Elixir.Module.Types.Descr.«atom/1» (Term.list A) = .ok (.map Y) ∧ TDA Nd L N (j + 1) (.map Y) ∧
      ∀ q, amemV (mapLookup Y (.atom "atom")) q = Bool.true ↔ q ∈ A := by
  obtain ⟨a, rest, rfl⟩ : ∃ a rest, A = a :: rest := by
    cases A with
    | nil => exact absurd rfl hne
    | cons a rest => exact ⟨a, rest, rfl⟩
  let S := mapPutAll [] ((a :: rest).map (·, Term.nil))
  have hS : ∀ q, (mapLookup S q).isSome = Bool.true ↔ q ∈ a :: rest := by
    intro q
    have := lookup_nil_pairs (a :: rest).reverse (fun x mx => ha x (List.mem_reverse.mp mx)) q
    rw [List.mem_reverse] at this
    have nil : mapLookup ([] : List (Term × Term)) q = none := rfl
    simp only [S]
    rw [mapLookup_mapPutAll, ← List.map_reverse, nil, Option.or_none, this]
  have keyS : ∀ e ∈ S, ∃ s, e.1 = .atom s := fun e me =>
    ha e.1 ((hS e.1).mp ((mapLookup_isSome S e.1).mpr ⟨e, me, compareExact_self _⟩))
  have valS : ∀ e ∈ S, e.2 = .nil := fun e me => by
    rcases mem_mapPutAll me with h | ⟨p, mp, he⟩
    · cases h
    · obtain ⟨b, -, rfl⟩ := List.mem_map.mp mp
      exact he
  have set : Lynx.Sets.elements? (.map S) = some S := by
    simp only [Lynx.Sets.elements?, List.all_eq_true]
    rw [ite_eq_left_iff.mpr fun h => absurd ?_ h]
    intro e me
    rw [valS e (mem_of_mem_mapEntries me)]
  refine ⟨[(.atom "atom", .tuple #[.atom "union", .map S])], ?_, ?_, fun q => ?_⟩
  · have pl : Term.properList? (Term.cons a (Term.list rest)) = some (a :: rest) := Term.properList?_list (a :: rest)
    simp only [Term.list] at pl ⊢
    simp [Elixir.Module.Types.Descr.«atom/1», Elixir.Module.Types.Descr.«atom_new/1», Erlang.erlang.«is_list/1»,
      Erlang.sets.«from_list/2», Erlang.sets.«from_list/1», pl]
    rfl
  · refine single_tdaT (j := j) (Or.inr (Or.inl ⟨rfl, ⟨Bool.true, S, rfl, set⟩, a, ?_⟩)) ?_
    · simp [amemV, (hS a).mpr List.mem_cons_self]
    · refine .tuple _ (fun x mx => ?_) (fun h a b c d e => by simp at e) (fun k x y e => by simp at e)
      simp at mx
      rcases mx with rfl | rfl
      · exact .atom _
      · refine .map _ (fun e me => ?_) (fun e me => ?_) (fun e me i hi => ?_)
        · obtain ⟨s, hs⟩ := keyS e me
          rw [hs]; exact .atom _
        · rw [valS e me]; exact .nil
        · obtain ⟨s, hs⟩ := keyS e me
          rw [hs] at hi; cases hi
  · have lk : mapLookup [(Term.atom "atom", Term.tuple #[.atom "union", .map S])] (.atom "atom") =
        some (.tuple #[.atom "union", .map S]) := by simp [mapLookup]
    rw [lk]
    exact hS q

end

/-- A key type `unnamed_keys?/2` accepts, of a level of a group, splits into no required atoms: it holds no atom,
every atom, or every atom but those of a list, while required atoms are finitely many. -/
theorem g_unnamedUG {Nd L : List Term} {N d K₀ : Nat} (pk : GPkg Nd L N (d + 1) K₀)
    {Fn Ty : Term → Prop} {K Kl M : Nat} (sp : SPkg Fn Nd Ty nodeExp K) {F : Nat → Term → Prop}
    (inF : ∀ {a}, TDA Nd L N (d + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
    (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S)
    (lift : ∀ {x}, TDA Nd L N (d + 1) x → ∀ w, GDen Nd L N (d + 1) x w ↔ TDen Nd Ty x w) (hM : 0 < M)
    {key atoms : Term} (tk : TDA Nd L N (d + 1) key) {rs : List Term} {neg : Term} {ds : List Term}
    (ok : SplitOk rs neg ds) (nr : ∀ N', neg = .map N' → rs = [])
    (sk : ∀ κ, SplitKey rs neg ds κ ↔ GKeyD Nd L N (d + 1) key κ) {m : Nat} (hm : K₀ + 3 + K + Kl ≤ m)
    (h : Elixir.STTDescrProofsTest.«unnamed_keys?/2» (D m) key atoms = .ok (.atom "true")) : rs = [] := by
  simp only [Elixir.STTDescrProofsTest.«unnamed_keys?/2», Lynx.Except.andAlso_eq_true] at h
  obtain ⟨hk, h⟩ := h
  obtain ⟨as, ks, rfl, -, ha, -⟩ := keys_ok hk
  cases rs with
  | nil => rfl
  | cons r rest =>
    exfalso
    obtain ⟨a, rfl⟩ := ok.hrs r List.mem_cons_self
    have hneg : neg = .atom "nil" := by
      rcases ok.hneg with e | ⟨N', e⟩
      · exact e
      · cases nr N' e
    subst hneg
    have strs : ∀ s, GDen Nd L N (d + 1) key ⟨.atm (.atom s), wf_atm _⟩ ↔ .atom s ∈ Term.atom a :: rest := fun s => by
      rw [show GDen Nd L N (d + 1) key ⟨.atm (.atom s), wf_atm _⟩ ↔ GKeyD Nd L N (d + 1) key (.atom s) from Iff.rfl,
        ← sk]
      simp [SplitKey]
    obtain ⟨c, hc⟩ := fresh_str ((as.filterMap fun r => match r with
      | .atom s => some s
      | _ => none) ++ ((Term.atom a :: rest).filterMap fun r => match r with
      | .atom s => some s
      | _ => none))
    have nc : ¬GDen Nd L N (d + 1) key ⟨.atm (.atom c), wf_atm _⟩ := fun hk => hc (List.mem_append_right _
      (List.mem_filterMap.mpr ⟨_, (strs c).mp hk, rfl⟩))
    have tA := atom0_tdaUG (Nd := Nd) (L := L) (N := N) d
    have inA : ∀ q, GDen Nd L N (d + 1) (.map [(.atom "atom", .tuple #[.atom "negation", .map []])])
        ⟨.atm q, wf_atm q⟩ := fun q => (gden_atmKG pk q).mpr (by simp [amemV, mapLookup])
    simp only [Elixir.Module.Types.Descr.«atom/0», pure, Except.pure, Lynx.Except.ok_bind] at h
    rw [g_disj2 pk tk tA (by omega)] at h
    by_cases dj : ∀ w, GDen Nd L N (d + 1) key w →
        GDen Nd L N (d + 1) (.map [(.atom "atom", .tuple #[.atom "negation", .map []])]) w → False
    · exact dj _ ((strs a).mpr List.mem_cons_self) (inA _)
    rw [bp_false.mpr dj] at h
    rw [g_sub2 pk tA tk (by omega)] at h
    by_cases sb : GSub Nd L N (d + 1) (.map [(.atom "atom", .tuple #[.atom "negation", .map []])]) key
    · exact nc (sb _ (inA _))
    rw [bp_false.mpr sb] at h
    simp only [boolAtom, Bool.false_eq_true, ↓reduceIte, Lynx.Except.orElse_false] at h
    cases as with
    | nil => simp [Erlang.erlang.«/=/2», Term.list] at h
    | cons a' A' =>
      have ne : Erlang.erlang.«/=/2» (Term.list (a' :: A')) .nil = .ok (.atom "true") := by
        simp [Erlang.erlang.«/=/2», Term.list]
      rw [ne, Lynx.Except.andAlso_true] at h
      obtain ⟨cd, hcd, rcd, scd⟩ := (ops [] 0 hM).opt_diff (inF tA) (inF tk) (m := m) (by omega)
      obtain ⟨Y, rY, tY, sY⟩ := atoms_tdaUG (Nd := Nd) (L := L) (N := N) d (a' :: A') ha (by simp)
      simp only [Elixir.Module.Types.Descr.«opt_difference/2», rcd, rY, Lynx.Except.ok_bind] at h
      rw [sub2_eq, g_sub3T sp (sub hcd) (sub (inF tY)) (by omega)] at h
      by_cases s : TSub Nd Ty cd (.map Y)
      · have h₁ : TDen Nd Ty cd ⟨.atm (.atom c), wf_atm _⟩ :=
          (scd _).mpr ⟨(lift tA _).mp (inA _), fun h' => nc ((lift tk _).mpr h')⟩
        have h₂ := (lift tY _).mpr (s _ h₁)
        rw [gden_atmKG pk, sY] at h₂
        exact hc (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, h₂, rfl⟩))
      · rw [bp_false.mpr s] at h; simp [boolAtom] at h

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

/-- The named keys of `:keep` and `:reject` of a value with values, on the lines of a static map type of a group. -/
theorem g_hkL_valUG {v : Term} (hv : TDA Nd L N n v) (vne : ∃ x, TDen Nd Ty v x) (keep : Bool) (k : Nat)
    (hk : K₀ + K₀ + 3 + Kp + Kl + K + Kb ≤ k) :
    HkLUG Nd L N n Ty F M k (.tuple #[v, .atom "false"]) (if keep then "keep" else "reject") := by
  obtain ⟨ob, -, -, -, -⟩ := fetch_base pl sp sp' up tr mapC inF sub (fun i hi => ops [] i hi) lift
  have subB : ∀ {a}, TDA Nd L N n a → Ty a := fun h => sub (inF (tda_mono (Nat.le_succ n) h))
  have inB : ∀ {a}, TDA Nd L N n a → F 0 a := fun h => inF (tda_mono (Nat.le_succ n) h)
  have hKB : Kp + 3 ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 := by omega
  have opsB := ob.mopsE.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
  have dopsB := ob.mdopsE.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
  have mz : MapEx (TDA Nd L N n) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb + 4) := fun fx =>
    let ⟨b, r, e⟩ := mapEx_up sp' up tr subB ob.none hKB opsB dopsB mapC fx
    ⟨b, fun m hm => r m (by omega), e⟩
  have ob' : OptBase (TDA Nd L N n) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := ob.mono (by omega)
  have obT' : OptBase Ty GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := obT.mono (by omega)
  have cv : ∀ {x}, MField (TDA Nd L N n) x → ∀ w, denMF (TDA Nd L N n) (TDen Nd Ty) x w = denMF Ty (TDen Nd Ty) x w :=
    fun fx w => denMF_subC sp.gc subB (show K + 3 ≤ K + K₀ + 3 by omega) (pl.gc.ops.mono (by omega))
      ((⟨pl.gc.diff⟩ : ElemDiff (TDA Nd L N n) K₀).mono (by omega)) fx w
  have opsA : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) S :=
    fun S i hi => (ops S i hi).restrict id id id (by omega)
  intro lines hl hc bd a
  have := hk_valUG ob' mz obT' mono sub opsA inB cv (n := k + 6) (by omega) hv vne keep lines hl hc bd a
  cases keep <;> exact this

end

/-- `map_update/5` with `:keep` and `:reject` at a key type without named atoms, on static types with arrows of a
group: an error exactly when `map_get/2` selects no value. -/
theorem g_update_foundUG {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {map key value atoms : Term} (cm : Canonical map) (ck : Canonical key) (cv : Canonical value)
    (hmp : «arrows_static?/2» map (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hk : «arrows_static?/2» key (.tuple #[.integer n, node]) = .ok (.atom "true"))
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m → ∀ keep : Bool,
      Elixir.STTDescrProofsTest.«unnamed_keys?/2» (D m) key atoms = .ok (.atom "true") →
      Elixir.Module.Types.Descr.«empty?/1» (D m) value = .ok (.atom "false") → ∀ r,
      Elixir.Module.Types.Descr.«map_update/5» (D m) map key value (.atom (if keep then "keep" else "reject"))
        (.atom "true") = .ok r → r ≠ .atom "badmap" →
      ∃ G T' e, Elixir.Module.Types.Descr.«map_get/2» (D m) map key = .ok G ∧ «got/1» G = .ok T' ∧
        Elixir.Module.Types.Descr.«empty?/1» (D m) T' = .ok (boolAtom e) ∧
        (((∃ er, r = .tuple #[.atom "error", er]) ∧ e = Bool.true) ∨
          ((∃ T Y er, r = .tuple #[T, Y, er]) ∧ e = Bool.false)) := by
  obtain ⟨Nd, L, N, mt, hx, pkL, -, lev⟩ := group_put_setup cn rn [map, key, value]
  obtain ⟨tM, stM⟩ := arrows_static_tda cn mt (n + 1) hmp cm (hx _ (by simp))
  obtain ⟨tK, stK⟩ := arrows_static_tda cn mt n hk ck (hx _ (by simp))
  obtain ⟨tV, svV⟩ := arrows_static_tda cn mt n hv cv (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL (n + 1)
  obtain ⟨rs, neg, ds, rk, ok, nr, na, sk⟩ := g_key_splitD pl.pk (tda_mono (Nat.le_succ _) tK) stK
    (fun Y e => by subst e; exact static_atom_set hk)
  obtain ⟨rk', rfl⟩ := atoms_of ok.hrs
  obtain ⟨Ds', rfl⟩ := atoms_of fun d md => let ⟨s, _, e⟩ := ok.hds d md; ⟨s, e⟩
  have nr' : ∀ N', neg = .map N' → rk' = [] := fun N' e => by have := nr N' e; cases rk' <;> simp_all
  rcases stM with rfl | ⟨X, rfl, sD⟩
  · refine ⟨K₀ + 1, fun m hm keep _ _ r run nb => ?_⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hk := rk m' (by omega)
    exfalso
    apply nb
    rcases svV with rfl | ⟨Z, rfl, sZ⟩
    · cases keep <;>
        simp [Elixir.Module.Types.Descr.«map_update/5», Lynx.Term.isMember, Erlang.erlang.«is_boolean/1»,
          Erlang.erlang.«=:=/2», hk, Lynx.Term.getMapKeys, Elixir.Module.Types.Descr.«map_update_unchecked/4»] at run <;>
        exact run.symm
    · cases keep <;>
        simp [Elixir.Module.Types.Descr.«map_update/5», Lynx.Term.isMember, Erlang.erlang.«is_boolean/1»,
          Erlang.erlang.«=:=/2», hk, getMapKeys_single, sZ, Elixir.Module.Types.Descr.«map_update_unchecked/4»] at run <;>
        exact run.symm
  obtain ⟨M₂, hM₂⟩ := old_boundUG X rk' Ds' neg
  obtain ⟨M₃, hM₃⟩ := get_bound X (rk'.map Term.atom) (Ds'.map Term.atom) neg
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, -, ops, lift, obT⟩ :=
    lev (n + 1 + 1) (M₂ + M₃ + 1)
  have tyV : Ty value := sub (inF (tda_mono (Nat.le_succ _) tV))
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 + K₀ + 1, fun m hm keep hun hne r run nb => ?_⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hk := rk m' (by omega)
  -- No named atoms.
  obtain rfl : rk' = [] := by
    have := g_unnamedUG pl.pk sp inF sub ops lift (by omega) (tda_mono (Nat.le_succ _) tK) ok nr sk
      (m := m' + 1) (by omega) hun
    cases rk' <;> simp_all
  -- The value has values.
  have vne : ∃ x, TDen Nd Ty value x := by
    rw [g_empty1T sp tyV (m := m' + 1) (by omega)] at hne
    by_cases h : ∀ w, ¬TDen Nd Ty value w
    · rw [bp_true.mpr h] at hne; simp [boolAtom] at hne
    · exact Classical.byContradiction fun e => h fun w hw => e ⟨w, hw⟩
  have hmd : Mode (if keep then "keep" else "reject") := by
    cases keep
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
  have upd : Elixir.Module.Types.Descr.«map_update/5» (D (m' + 1)) (.map X) key value
      (.atom (if keep then "keep" else "reject")) (.atom "true") =
      Elixir.Module.Types.Descr.«map_update_unchecked/4» (D (m' + 1)) (.map X)
        (splitT (([] : List String).map Term.atom) neg (Ds'.map Term.atom))
        (.tuple #[.tuple #[.atom "constant", .tuple #[value, .atom "false"]], .atom (if keep then "keep" else "reject")])
        (.atom "true") := by
    unfold Elixir.Module.Types.Descr.«map_update/5»
    rcases svV with rfl | ⟨Z, rfl, sZ⟩
    · cases keep <;> simp [Lynx.Term.isMember, Erlang.erlang.«is_boolean/1», Erlang.erlang.«=:=/2», hk,
        Lynx.Term.getMapKeys]
    · cases keep <;> simp [Lynx.Term.isMember, Erlang.erlang.«is_boolean/1», Erlang.erlang.«=:=/2», hk,
        getMapKeys_single, sZ]
  rcases g_flag_updateUG pl sp sp' up tr mapC mono inF sub ops lift obT tM sD ok nr' _ hmd
      (fun b R hb hR => by have := hM₂ b R hb hR; omega) (m := m' + 1) (by omega) upd
      (fun k ek => g_hkL_valUG pl sp sp' up tr mapC mono inF sub ops lift obT tV vne keep k (by omega)) run with
    rfl | ⟨er, extra, mis, f, b, only, hb, rfl, hres, -, -, -, hf⟩
  · exact absurd rfl nb
  have hf := hf (by cases keep <;> simp) rfl
  obtain ⟨G, runG, ⟨-, nG⟩ | ⟨rfl, -, b', hb', noKey⟩ | ⟨T', b', rfl, hT', -, hb', ⟨x₀, hx₀⟩, sT'⟩⟩ :=
    g_get pl sp sp' up tr mapC mono inF sub (fun i hi => ops [] i hi) lift tM sD ok
      (fun b R hb hR => by have := hM₃ b R hb hR; omega) (m := m' + 1) (by omega) hk
  · exact absurd only nG
  · rw [hb] at hb'
    cases hb'
    have f0 : f = Bool.false := by
      cases f
      · rfl
      · obtain ⟨x, w, hw, κ, hκ, e⟩ := hf.mp rfl
        rw [noKey w hw κ hκ] at e; cases e
    subst f0
    refine ⟨_, .map [], Bool.true, runG, by simp [«got/1», Elixir.Module.Types.Descr.«none/0»], ?_, ?_⟩
    · rw [g_empty1T sp (sub (fN 0)) (m := m' + 1) (by omega), bp_true.mpr fun w h => obT.den_none w h]
    · rcases hres with ⟨-, rfl⟩ | ⟨e, -⟩
      · exact Or.inl ⟨⟨_, rfl⟩, rfl⟩
      · cases e
  · rw [hb] at hb'
    cases hb'
    have f1 : f = Bool.true := hf.mpr (let ⟨w, hw, κ, hκ, e⟩ := (sT' x₀).mp hx₀; ⟨x₀, w, hw, κ, hκ, e⟩)
    subst f1
    refine ⟨_, T', Bool.false, runG, by simp [«got/1», pure, Except.pure], ?_, ?_⟩
    · rw [g_empty1T sp (sub hT') (m := m' + 1) (by omega), bp_false.mpr fun h => h x₀ hx₀]
    · rcases hres with ⟨e, -⟩ | ⟨-, T, Y, rfl⟩
      · cases e
      · exact Or.inr ⟨⟨T, Y, _, rfl⟩, rfl⟩

end Elixir.STTDescrProofsTest.Nest
