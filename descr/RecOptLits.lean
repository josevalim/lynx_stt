module

public import Erlang.program
public import RecOptZero

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Bounds on the literals of the results of the optimized unions and intersections of map fields: they keep the
literals of their operands, but for literals they build from a pair of leaves, one per pair. -/

/-- The literals of `r` are among those of `x` and `y`, or `r` is a single leaf. -/
def KeepL (x y r : Term) : Prop :=
  (∀ ok : Term → Prop, OField ok x → OField ok y → OField ok r) ∨ ∃ (k : Int) (tg f : Term), r = .tuple #[.integer k, tg, f]

theorem litsLe_ofield {n : Nat} {x : Term} (h : LitsLe n x) : ∃ U : List Term, U.length ≤ n ∧ OField (· ∈ U) x :=
  let ⟨U, l, w⟩ := h; ⟨U, l, Or.inr w⟩

theorem ofield_litsLe {U : List Term} {x : Term} (h : OField (· ∈ U) x) : LitsLe (U.length + 1) x := by
  rcases h with ⟨k, rfl⟩ | w
  · exact (litsLe_leaf _ _ _).mono (by omega)
  · exact ⟨U, by omega, w⟩

theorem KeepL.lits {x y r : Term} (h : KeepL x y r) {nx ny : Nat} (lx : LitsLe nx x) (ly : LitsLe ny y) :
    LitsLe (nx + ny + 1) r := by
  rcases h with k | ⟨k, tg, f, rfl⟩
  · obtain ⟨U, lU, oU⟩ := litsLe_ofield lx
    obtain ⟨V, lV, oV⟩ := litsLe_ofield ly
    have := ofield_litsLe (k (· ∈ U ++ V) (OField.mono (fun _ h => List.mem_append_left _ h) oU)
      (OField.mono (fun _ h => List.mem_append_right _ h) oV))
    exact this.mono (by simp; omega)
  · exact (litsLe_leaf _ _ _).mono (by omega)

variable {E Ein : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}

theorem opt_map_union_lits (ef : OptBase E V den K) (inc : ∀ {a}, Ein a → E a) {m : Nat} (hm : K + 2 ≤ m)
    {x y : Term} (hx₀ : MField Ein x) (hy₀ : MField Ein y) (S : List (Term × Term))
    (oe : OptSeen (OptUAt Ein Ein E V den K) S "map_union" (MLit Ein) (MLit Ein)) :
    ∃ r, Elixir.Module.Types.Descr.«opt_map_union/3» (D m) x y (.map S) = .ok r ∧ MField E r ∧
      KeepL x y r ∧
      ∀ w, denMF E den r w = (denMF E den x w || denMF E den y w) := by
  have up : ∀ t, MLit Ein t → MLit E t := fun _ => MLit.mono fun _ => inc
  have hx : MField E x := OField.mono up hx₀
  have hy : MField E y := OField.mono up hy₀
  obtain ⟨r₀, run₀, f₀, k₀, sem₀⟩ := map_union_field hx hy
  by_cases leaves : (∃ a b c, x = .tuple #[a, b, c]) ∧ (∃ a b c, y = .tuple #[a, b, c])
  · obtain ⟨⟨a₁, b₁, c₁, rfl⟩, ⟨a₂, b₂, c₂, rfl⟩⟩ := leaves
    obtain ⟨k₁, l₁, rfl, rfl, g₁₀, s₁₀, el₁⟩ := leafE hx₀
    obtain ⟨k₂, l₂, rfl, rfl, g₂₀, s₂₀, el₂⟩ := leafE hy₀
    have g₁ := TagV.mono (fun _ => inc) g₁₀
    have g₂ := TagV.mono (fun _ => inc) g₂₀
    have s₁ := FieldsV.mono (fun _ => inc) s₁₀
    have s₂ := FieldsV.mono (fun _ => inc) s₂₀
    by_cases n₁ : b₁ = .atom "open" ∧ l₁ = []
    · obtain ⟨rfl, rfl⟩ := n₁
      refine ⟨_, by unfold Elixir.Module.Types.Descr.«opt_map_union/3»; rfl, hx, Or.inl fun _ ox _ => ox, fun w => ?_⟩
      have top := denMF_top (E := E) (den := den) (.integer k₁) w
      simp only [fieldsTerm, Term.list, List.map] at top ⊢
      rw [top]; rfl
    by_cases n₂ : b₂ = .atom "open" ∧ l₂ = []
    · obtain ⟨rfl, rfl⟩ := n₂
      refine ⟨_, ?_, hy, Or.inl fun _ _ oy => oy, fun w => ?_⟩
      · unfold Elixir.Module.Types.Descr.«opt_map_union/3»
        split
        · rename_i heq; exact (leaf_not_top n₁ heq).elim
        · simp_all
        · rename_i h; exact (h (.integer k₂) (by simp [fieldsTerm, Term.list])).elim
      · have top := denMF_top (E := E) (den := den) (.integer k₂) w
        simp only [fieldsTerm, Term.list, List.map] at top ⊢
        rw [top]; simp
    have w₁ : Bdd (MLit E) (.tuple #[.integer k₁, b₁, fieldsTerm l₁]) :=
      hx.resolve_left fun ⟨k, e⟩ => leaf_not_top n₁ e
    have w₂ : Bdd (MLit E) (.tuple #[.integer k₂, b₂, fieldsTerm l₂]) :=
      hy.resolve_left fun ⟨k, e⟩ => leaf_not_top n₂ e
    by_cases same : compareExact (fuel (.tuple #[.integer k₂, b₂, fieldsTerm l₂]) (.tuple #[.integer k₁, b₁, fieldsTerm l₁])) (.tuple #[.integer k₂, b₂, fieldsTerm l₂]) (.tuple #[.integer k₁, b₁, fieldsTerm l₁]) = .eq
    · refine ⟨_, ?_, hx, Or.inl fun _ ox _ => ox, fun w => by rw [denMF_exact hx hy same, Bool.or_self]⟩
      unfold Elixir.Module.Types.Descr.«opt_map_union/3»
      split
      · rename_i heq; exact (leaf_not_top n₁ heq).elim
      · rename_i heq _; exact (leaf_not_top n₂ heq).elim
      simp only [leaf_guard]
      rw [ite_eq_left (by simpa using same)]
      rfl
    rcases opt_bdd_seen_map S (.atom "map_union") (.tuple #[.integer k₁, b₁, fieldsTerm l₁])
      (.tuple #[.integer k₂, b₂, fieldsTerm l₂]) with seen | ⟨S', ok⟩
    · refine ⟨r₀, ?_, f₀, Or.inl fun ok => k₀ ok, sem₀⟩
      unfold Elixir.Module.Types.Descr.«opt_map_union/3»
      split
      · rename_i heq; exact (leaf_not_top n₁ heq).elim
      · rename_i heq _; exact (leaf_not_top n₂ heq).elim
      simp only [leaf_guard]
      rw [ite_eq_right (by simpa using same)]
      simp [seen, run₀]
    have d₁ := fun w => denMF_leaf ef (k := k₁) s₁ g₁ w
    have d₂ := fun w => denMF_leaf ef (k := k₂) s₂ g₂ w
    -- leaves with domains are unioned as BDDs
    by_cases atoms : ¬∃ t₁ t₂ : String, b₁ = .atom t₁ ∧ b₂ = .atom t₂
    · refine ⟨r₀, ?_, f₀, Or.inl fun ok => k₀ ok, sem₀⟩
      rw [← run₀, map_union_bdd (not_top_of_ok w₁ mlit_not) (not_top_of_ok w₂ mlit_not)]
      unfold Elixir.Module.Types.Descr.«opt_map_union/3»
      split
      · rename_i heq; exact (leaf_not_top n₁ heq).elim
      · rename_i heq _; exact (leaf_not_top n₂ heq).elim
      simp only [leaf_guard]
      rw [ite_eq_right (by simpa using same)]
      simp [ok, atoms_guard g₁ g₂ atoms]
    obtain ⟨t₁, t₂, rfl, rfl⟩ := Classical.not_not.mp atoms
    replace g₁ := g₁.of_atom
    replace g₂ := g₂.of_atom
    obtain ⟨st, run, strat⟩ := strat_val ef inc (m := m) (by omega) (field_sub_ok ef (m := m) (by omega)) g₁ g₂ s₁₀ s₂₀
      (fieldsV_elem s₁₀) (fieldsV_elem s₂₀) S'
      (oe _ _ S' (Bdd.leaf_iff.mp (hx₀.resolve_left fun ⟨k, e⟩ => leaf_not_top n₁ e))
        (Bdd.leaf_iff.mp (hy₀.resolve_left fun ⟨k, e⟩ => leaf_not_top n₂ e)) ok)
    rcases strat with ⟨key, v₁, v₂, f, l, rfl, rf, rs, sl, el, sem⟩ | ⟨rfl, sub⟩ | ⟨rfl, sub⟩ | rfl
    · obtain ⟨len, ⟨s, rfl, ls, look⟩, sem⟩ := sem
      obtain ⟨k, hk, key⟩ := leaf_new_key t₁ g₁ (l.map fun e => .tuple #[e.1, e.2])
      have nt : ¬(Term.atom t₁ = .atom "open" ∧ l = []) := by
        rintro ⟨-, rfl⟩
        cases l₁ with
        | nil => simp [mapLookup] at ls
        | cons _ _ => simp at len
      refine ⟨.tuple #[.integer k, .atom t₁, fieldsTerm l], ?_, leaf_field (TagV.atom g₁) sl key,
        Or.inr ⟨k, _, _, rfl⟩, fun w => ?_⟩
      · unfold Elixir.Module.Types.Descr.«opt_map_union/3»
        split
        · rename_i heq; exact (leaf_not_top n₁ heq).elim
        · rename_i heq _; exact (leaf_not_top n₂ heq).elim
        simp only [leaf_guard]
        rw [ite_eq_right (by simpa using same)]
        have hk' : Elixir.Module.Types.Descr.«bdd_leaf_new/2» (.atom t₁) (fieldsTerm l) =
            .ok (.tuple #[.integer k, .atom t₁, fieldsTerm l]) := hk
        simp [ok, run, Erlang.erlang.«is_atom/1», Lynx.Except.andAlso, rf, rs, hk']
      · apply Bool.eq_iff_iff.mpr
        rw [Bool.or_eq_true, denMF_leaf ef sl (TagV.atom g₁) w, d₁, d₂]
        exact sem w
    · refine ⟨_, ?_, hy, Or.inl fun _ _ oy => oy, fun w => ?_⟩
      · unfold Elixir.Module.Types.Descr.«opt_map_union/3»
        split
        · rename_i heq; exact (leaf_not_top n₁ heq).elim
        · rename_i heq _; exact (leaf_not_top n₂ heq).elim
        simp only [leaf_guard]
        rw [ite_eq_right (by simpa using same)]
        simp [ok, run, Erlang.erlang.«is_atom/1», Lynx.Except.andAlso]
      · apply Bool.eq_iff_iff.mpr
        rw [Bool.or_eq_true, d₁, d₂]
        exact ⟨Or.inr, fun h => h.elim (sub w) id⟩
    · refine ⟨_, ?_, hx, Or.inl fun _ ox _ => ox, fun w => ?_⟩
      · unfold Elixir.Module.Types.Descr.«opt_map_union/3»
        split
        · rename_i heq; exact (leaf_not_top n₁ heq).elim
        · rename_i heq _; exact (leaf_not_top n₂ heq).elim
        simp only [leaf_guard]
        rw [ite_eq_right (by simpa using same)]
        simp [ok, run, Erlang.erlang.«is_atom/1», Lynx.Except.andAlso]
      · apply Bool.eq_iff_iff.mpr
        rw [Bool.or_eq_true, d₁, d₂]
        exact ⟨Or.inl, fun h => h.elim id (sub w)⟩
    · obtain ⟨r, hr, okr, semr⟩ := union_ok w₁ w₂
      refine ⟨r, ?_, Or.inr (okr _ w₁ w₂), Or.inl fun ok ox oy => ?_, fun w => ?_⟩
      · unfold Elixir.Module.Types.Descr.«opt_map_union/3»
        split
        · rename_i heq; exact (leaf_not_top n₁ heq).elim
        · rename_i heq _; exact (leaf_not_top n₂ heq).elim
        simp only [leaf_guard]
        rw [ite_eq_right (by simpa using same)]
        simp [ok, run, Erlang.erlang.«is_atom/1», Lynx.Except.andAlso, hr]
      · rcases ox with ⟨k', e⟩ | ox
        · exact absurd e (leaf_not_top n₁)
        rcases oy with ⟨k', e⟩ | oy
        · exact absurd e (leaf_not_top n₂)
        exact Or.inr (okr _ ox oy)
      · rw [denMF_bdd (okr _ w₁ w₂), denMF_bdd w₁, denMF_bdd w₂, semr _ (valM_resp w)]
  -- A leaf and a node: the node is walked to unite the leaf into it.
  have walk : ∀ {a b : Term}, MField E a → Bdd (MLit E) b → (∃ (k : Int) (tg f : Term), a = .tuple #[.integer k, tg, f]) →
      (∃ h lit c u e, b = .tuple #[h, lit, c, u, e]) →
      (∃ r, Elixir.Module.Types.Descr.«opt_map_union/3» (D m) a b (.map S) = .ok r ∧ MField E r ∧
        KeepL a b r ∧
        ∀ w, denMF E den r w = (denMF E den a w || denMF E den b w)) ∧
      (∃ r, Elixir.Module.Types.Descr.«opt_map_union/3» (D m) b a (.map S) = .ok r ∧ MField E r ∧
        KeepL b a r ∧
        ∀ w, denMF E den r w = (denMF E den b w || denMF E den a w)) := by
    rintro a b ha wb ⟨k, tag, f, rfl⟩ ⟨h, lit, c, u, e, rfl⟩
    obtain ⟨k, l₁, ek, rfl, g₁, s₁, el₁⟩ := leafE ha
    cases ek
    by_cases n₁ : tag = .atom "open" ∧ l₁ = []
    · obtain ⟨rfl, rfl⟩ := n₁
      have top := fun w => denMF_top (E := E) (den := den) (.integer k) w
      simp only [fieldsTerm, Term.list, List.map] at top ha ⊢
      refine ⟨⟨_, by unfold Elixir.Module.Types.Descr.«opt_map_union/3»; rfl, ha, Or.inl fun _ oa _ => oa,
        fun w => by rw [top]; rfl⟩, ⟨_, ?_, ha, Or.inl fun _ _ oa => oa, fun w => by rw [top]; simp⟩⟩
      unfold Elixir.Module.Types.Descr.«opt_map_union/3»
      split
      · exfalso; simp_all
      · simp_all [pure, Except.pure]
      · rename_i h₂; exact (h₂ _ rfl).elim
    have wa : Bdd (MLit E) (.tuple #[.integer k, tag, fieldsTerm l₁]) :=
      ha.resolve_left fun ⟨k, e⟩ => leaf_not_top n₁ e
    have ma := Bdd.leaf_iff.mp wa
    obtain ⟨r, run, keep, sem⟩ := union_leaf_spec (d := D m)
      (fn := .function false "Elixir.Module.Types.Descr" "opt_map_union_leaf" 2 #[]) (Q := MLit E)
      (R := fun ρ => ∃ w, ρ = valM E den w) (fun ρ ⟨w, e⟩ => e ▸ valM_resp w) ⟨k, _, _, rfl⟩
      (fun a' ma' la' => map_union_leaf_spec ef (by omega) ma a' ma' la') _ _ wb (fun _ h => h)
    have wr := keep _ wb ma
    have ok_r : ∀ ok : Term → Prop, OField ok (.tuple #[.integer k, tag, fieldsTerm l₁]) →
        OField ok (.tuple #[h, lit, c, u, e]) → OField ok r := by
      intro ok oa ob
      rcases oa with ⟨k', e'⟩ | oa
      · exact absurd e' (leaf_not_top n₁)
      rcases ob with ⟨k', e'⟩ | ob
      · simp at e'
      exact Or.inr (keep ok ob (Bdd.leaf_iff.mp oa))
    have sem_r : ∀ w, denMF E den r w = (denMF E den (.tuple #[h, lit, c, u, e]) w ||
        denMF E den (.tuple #[.integer k, tag, fieldsTerm l₁]) w) := fun w => by
      rw [denMF_bdd wr, sem _ ⟨w, rfl⟩, denMF_bdd wb, denMF_bdd wa, eval_leaf]
    exact ⟨⟨r, by rw [opt_map_union_leaf_node _ (fun _ => leaf_not_top n₁)]; exact run, Or.inr wr,
        Or.inl fun ok oa ob => ok_r ok oa ob, fun w => by rw [sem_r, Bool.or_comm]⟩,
      ⟨r, by rw [opt_map_union_node_leaf _ (fun _ => leaf_not_top n₁)]; exact run, Or.inr wr,
        Or.inl fun ok ob oa => ok_r ok oa ob, sem_r⟩⟩
  by_cases ln : (∃ (k : Int) (tg f : Term), x = .tuple #[.integer k, tg, f]) ∧ ∃ h lit c u e, y = .tuple #[h, lit, c, u, e]
  · exact (walk hx (hy.resolve_left fun ⟨k, e⟩ => by obtain ⟨h, lit, c, u, e', rfl⟩ := ln.2; simp at e) ln.1 ln.2).1
  by_cases nl : (∃ h lit c u e, x = .tuple #[h, lit, c, u, e]) ∧ ∃ (k : Int) (tg f : Term), y = .tuple #[.integer k, tg, f]
  · exact (walk hy (hx.resolve_left fun ⟨k, e⟩ => by obtain ⟨h, lit, c, u, e', rfl⟩ := nl.1; simp at e) nl.2 nl.1).2
  -- Anything else is a plain union.
  have leafI : ∀ {z : Term}, MField E z → (∃ a b c, z = .tuple #[a, b, c]) → ∃ (k : Int) (tg f : Term), z = .tuple #[.integer k, tg, f] := by
    rintro z hz ⟨a, b, c, rfl⟩
    obtain ⟨k, l, rfl, -⟩ := leafE hz
    exact ⟨k, b, c, rfl⟩
  refine ⟨r₀, ?_, f₀, Or.inl fun ok => k₀ ok, sem₀⟩
  rw [opt_map_union_fallback _ _ _ _ (by
      by_cases h : ∃ a b c, x = .tuple #[a, b, c]
      · exact Or.inr fun a b c e => leaves ⟨h, a, b, c, e⟩
      · exact Or.inl fun a b c e => h ⟨a, b, c, e⟩) (by
      by_cases h : ∃ a b c, x = .tuple #[a, b, c]
      · exact Or.inr fun a b c e f ey => ln ⟨leafI hx h, a, b, c, e, f, ey⟩
      · exact Or.inl fun a b c e => h ⟨a, b, c, e⟩) (by
      by_cases h : ∃ a b c, y = .tuple #[a, b, c]
      · exact Or.inl fun a b c e f ex => nl ⟨⟨a, b, c, e, f, ex⟩, leafI hy h⟩
      · exact Or.inr fun a b c e => h ⟨a, b, c, e⟩)]
  exact run₀


/-- The results of a function on the literals of a list have their literals in one list. -/
theorem lits_collect {c : Nat} {P : Term → Prop} {Q : Term → Term → Prop} :
    ∀ U : List Term, (∀ a ∈ U, P a → ∃ r, Q a r ∧ LitsLe c r) →
      ∃ W : List Term, W.length ≤ c * U.length ∧ ∀ a ∈ U, P a → ∃ r, Q a r ∧ Bdd (· ∈ W) r
  | [], _ => ⟨[], by simp, fun a h => by simp at h⟩
  | a :: U, h => by
    obtain ⟨W, lW, hW⟩ := lits_collect U (fun b hb pb => h b (List.mem_cons_of_mem _ hb) pb)
    by_cases pa : P a
    · obtain ⟨r, q, V, lV, wV⟩ := h a (List.mem_cons_self ..) pa
      refine ⟨V ++ W, by simp only [List.length_append, List.length_cons, Nat.mul_succ]; omega, fun b hb pb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨r, q, wV.mono fun _ h => List.mem_append_left _ h⟩
      · obtain ⟨r', q', w'⟩ := hW b hb pb
        exact ⟨r', q', w'.mono fun _ h => List.mem_append_right _ h⟩
    · refine ⟨W, by simp only [List.length_cons, Nat.mul_succ]; omega, fun b hb pb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd pb pa
      · exact hW b hb pb

/-- Optimized intersections of two map leaves have at most two literals. -/
theorem leaf_inter_lits (ef : OptBase E V den K) (inc : ∀ {a}, Ein a → E a) (tin : Ein (.atom "term"))
    (nin : Ein (.map [])) {m : Nat} (hm : K + 2 ≤ m) {k₁ k₂ : Int} {a₁ b₁ a₂ b₂ : Term}
    (lx₀ : MLit Ein (.tuple #[.integer k₁, a₁, b₁])) (ly₀ : MLit Ein (.tuple #[.integer k₂, a₂, b₂]))
    (S : List (Term × Term)) (oe : OptSeen (OptIAt Ein Ein E V den K) S "map_intersection" (MLit Ein) (MLit Ein)) :
    ∃ r, Elixir.Module.Types.Descr.«opt_map_intersection/3» (D m) (.tuple #[.integer k₁, a₁, b₁])
        (.tuple #[.integer k₂, a₂, b₂]) (.map S) = .ok r ∧ LitsLe 2 r := by
  have lx := MLit.mono (fun _ => inc) lx₀
  have ly := MLit.mono (fun _ => inc) ly₀
  obtain ⟨l₁, rfl, g₁₀, s₁₀, n₁, -, c₁⟩ := mlit_leaf lx₀
  obtain ⟨l₂, rfl, g₂₀, s₂₀, n₂, -, c₂⟩ := mlit_leaf ly₀
  by_cases same : compareExact (fuel (.tuple #[.integer k₂, a₂, fieldsTerm l₂]) (.tuple #[.integer k₁, a₁, fieldsTerm l₁])) (.tuple #[.integer k₂, a₂, fieldsTerm l₂]) (.tuple #[.integer k₁, a₁, fieldsTerm l₁]) = .eq
  · exact ⟨_, opt_map_inter_sameG n₁ n₂ same, (litsLe_leaf _ _ _).mono (by omega)⟩
  rcases opt_bdd_seen_map S (.atom "map_intersection") (.tuple #[.integer k₁, a₁, fieldsTerm l₁])
      (.tuple #[.integer k₂, a₂, fieldsTerm l₂]) with seen | ⟨S', ok⟩
  · have wx := Bdd.leaf_iff.mpr lx
    have wy := Bdd.leaf_iff.mpr ly
    obtain ⟨r, hr, keep, -⟩ := inter_ok wx wy
    exact ⟨r, by rw [(opt_map_inter_leavesG n₁ n₂ same).1 seen, map_intersection_bdd (not_top_of_ok wx mlit_not)
      (not_top_of_ok wy mlit_not), hr], litsLe_op (fun ok => keep ok) (litsLe_leaf _ _ _) (litsLe_leaf _ _ _)⟩
  rw [(opt_map_inter_leavesG n₁ n₂ same).2 _ ok]
  rcases literal_valI ef.mopsE ef.mdopsE ef.msemZ.sound (Kf := K + 1) (show K + 1 + 1 ≤ m by omega) (by omega)
    inc tin nin (opt_ifun S' (oe _ _ S' lx₀ ly₀ ok)) (S := []) rfl g₁₀ g₂₀ s₁₀ s₂₀ with ⟨tR, l, run, gR, sl, sem⟩ | ⟨disj, run⟩
  · obtain ⟨k, hk, key⟩ := leaf_new_keyM gR (l.map fun e => .tuple #[e.1, e.2])
    have hk' : Elixir.Module.Types.Descr.«bdd_leaf_new/2» tR (fieldsTerm l) =
        .ok (.tuple #[.integer k, tR, fieldsTerm l]) := hk
    refine ⟨.tuple #[.integer k, tR, fieldsTerm l], ?_, (litsLe_leaf _ _ _).mono (by omega)⟩
    simp only [optMapIFun] at run
    simp [Elixir.Module.Types.Descr.«opt_map_leaf_intersection/3», run, hk']
  · refine ⟨.atom "bdd_bot", ?_, litsLe_bot.mono (Nat.zero_le _)⟩
    simp only [optMapIFun] at run
    simp [Elixir.Module.Types.Descr.«opt_map_leaf_intersection/3», run, Lynx.Except.tryWith,
      Lynx.Exception.classTerm, Lynx.Exception.reason]

/-- Pushing an open map literal below closed literals keeps the literals of both. -/
theorem push_lits (ef : OptBase E V den K) {m : Nat} (hm : K + 1 ≤ m) {H : Int} {lo : List (Term × Term)}
    (hL : MLit E (.tuple #[.integer H, .atom "open", fieldsTerm lo])) (hH : 0 ≤ H) {b : Term} (wb : Bdd (MLit E) b) :
    ∃ r, Elixir.Module.Types.Descr.«bdd_open_leaf_intersection/3» (D m) b (.tuple #[.integer H, .atom "open", fieldsTerm lo])
        (.function false "Elixir.Module.Types.Descr" "map_closed_subtype_of_open?" 2 #[]) = .ok r ∧
      ∀ U : List Term, Bdd (· ∈ U) b → Bdd (· ∈ .tuple #[.integer H, .atom "open", fieldsTerm lo] :: U) r := by
  obtain ⟨n, rfl, hn⟩ := succ_of_le hm
  have so : FieldsV E lo := by
    obtain ⟨⟨_, _, l', e, -, sl'⟩, -⟩ := hL
    obtain ⟨-, -, e₂⟩ := tuple3_eq e
    rwa [fieldsTerm_inj e₂]
  have gen := open_leaf_ok (Val := fun ρ => ∃ w, ρ = valM E den w) (fun ρ ⟨w, e⟩ => e ▸ valM_resp w)
    (ok := MLit E) (d := D (n + 1)) hL
    (fun k cl h => by
      obtain ⟨l, -, -, -, -, -, kc⟩ := mlit_leaf h
      exact closed_lt_openM (kc rfl) hH cl _)
    (fun k cl h => by
      obtain ⟨⟨k', tag, l, e, -, sl⟩, -⟩ := h
      obtain ⟨-, e₁, e₂⟩ := tuple3_eq e
      subst e₂ e₁
      obtain ⟨c, runc, sound⟩ := cso_val ef (m := n) (by omega) _ l _ (Nat.le_refl _) sl so
      refine ⟨c, by
        rw [Erlang.program.«Elixir.Module.Types.Descr:map_closed_subtype_of_open?/2».pure (external := false)]
        exact runc, fun cc ρ ⟨w, hw⟩ hρ => ?_⟩
      subst hw
      have lit : MapLitV E (.tuple #[.integer k, .atom "closed", fieldsTerm l]) := MapLitV.atom (Or.inr rfl) sl
      have ns := nsem_lit.mp ((valM_iff ef.mopsE ef.mdopsE ef.semR lit).mp hρ)
      exact (valM_iff ef.mopsE ef.mdopsE ef.semR hL.1).mpr (nsem_lit.mpr ⟨fun s => sound cc s _ (ns s), fun k i => Or.inl rfl⟩))
  obtain ⟨r, run, -, -⟩ := gen (MLit E) b wb (fun t h => h)
  refine ⟨r, run, fun U wU => ?_⟩
  obtain ⟨r', run', okr', -⟩ := gen (fun t => t ∈ U ∧ MLit E t) b (Bdd.and wU wb) (fun t h => h.2)
  rw [run] at run'
  cases run'
  exact okr' _ (fun t h => List.mem_cons_of_mem _ h.1) (List.mem_cons_self ..)

/-- Optimized intersections of a BDD of map literals with a closed literal have at most three literals per literal of
the BDD, and one more. -/
theorem closed_lits (ef : OptBase E V den K) (inc : ∀ {a}, Ein a → E a) (tin : Ein (.atom "term"))
    (nin : Ein (.map [])) {m : Nat} (hm : K + 3 ≤ m) {k : Int} {l : List (Term × Term)}
    (ll₀ : MLit Ein (.tuple #[.integer k, .atom "closed", fieldsTerm l])) {b : Term} (wb : Bdd (MLit Ein) b)
    (S : List (Term × Term)) (f : Term)
    (hpure : ∀ n a, (D (n + 1)).pure f #[a, .tuple #[.integer k, .atom "closed", fieldsTerm l]] =
      Elixir.Module.Types.Descr.«opt_map_intersection/3» (D n) a (.tuple #[.integer k, .atom "closed", fieldsTerm l])
        (.map S))
    (oe : OptSeen (OptIAt Ein Ein E V den K) S "map_intersection" (MLit Ein) (MLit Ein)) :
    ∃ r, Elixir.Module.Types.Descr.«bdd_closed_leaf_intersection/3» (D m) b
        (.tuple #[.integer k, .atom "closed", fieldsTerm l]) f = .ok r ∧
      ∀ n, LitsLe n b → LitsLe (3 * n + 1) r := by
  obtain ⟨r, run, -, -⟩ := closed_map_val ef inc tin nin hm ll₀ wb S f hpure oe
  refine ⟨r, run, fun nb ⟨U, lU, wU⟩ => ?_⟩
  obtain ⟨n, rfl, hn⟩ := succ_of_le (show K + 2 + 1 ≤ m by omega)
  obtain ⟨W, lW, hW⟩ := lits_collect (c := 2) (P := MLit Ein)
    (Q := fun a r => (D (n + 1)).pure f #[a, .tuple #[.integer k, .atom "closed", fieldsTerm l]] = .ok r) U
    (fun a _ ha => by
      have ha₀ := ha
      obtain ⟨⟨k', tag', l'', rfl, -, -⟩, -, -⟩ := ha
      obtain ⟨r, run, lr⟩ := leaf_inter_lits ef inc tin nin (m := n) (by omega) ha₀ ll₀ S oe
      exact ⟨r, by rw [hpure]; exact run, lr⟩)
  let W' := Term.tuple #[.integer k, .atom "closed", fieldsTerm l] :: (U ++ W)
  obtain ⟨r', run', wr', -⟩ := closed_leaf_semI (D (n + 1)) f _ (fun t => t ∈ U ∧ MLit Ein t) (· ∈ W')
    (fun t h => List.mem_cons_of_mem _ (List.mem_append_left _ h.1)) (fun _ => False) (fun _ h => h.elim)
    (List.mem_cons_self ..) ⟨k, _, _, rfl⟩
    (fun a ⟨ma, ha⟩ => by
      obtain ⟨r, q, w⟩ := hW a ma ha
      exact ⟨r, q, w.mono fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h), fun _ h => h.elim⟩)
    _ b (Bdd.and wU wb) (fun t h => h)
  rw [run] at run'
  cases run'
  exact ⟨W', by simp only [W', List.length_cons, List.length_append]; omega, wr'⟩

/-- Optimized intersections of map types have a number of literals bounded by those of their operands. -/
theorem opt_map_inter_lits (ef : OptBase E V den K) (inc : ∀ {a}, Ein a → E a) (tin : Ein (.atom "term"))
    (nin : Ein (.map [])) {m : Nat} (hm : K + 3 ≤ m) {x y : Term} (fx : MField Ein x)
    (fy : MField Ein y) (S : List (Term × Term))
    (oe : OptSeen (OptIAt Ein Ein E V den K) S "map_intersection" (MLit Ein) (MLit Ein)) :
    ∃ r, Elixir.Module.Types.Descr.«opt_map_intersection/3» (D m) x y (.map S) = .ok r ∧
      ∀ nx ny, LitsLe nx x → LitsLe ny y → LitsLe (3 * (nx + ny) + 3) r := by
  have up : ∀ t, MLit Ein t → MLit E t := fun _ => MLit.mono fun _ => inc
  rcases fx with ⟨k, rfl⟩ | wx
  · exact ⟨y, by unfold Elixir.Module.Types.Descr.«opt_map_intersection/3»; rfl, fun _ _ _ ly => ly.mono (by omega)⟩
  rcases fy with ⟨k, rfl⟩ | wy
  · exact ⟨x, opt_map_inter_top_eqG (not_top_of_ok wx mlit_not), fun _ _ lx _ => lx.mono (by omega)⟩
  have wxE : Bdd (MLit E) x := wx.mono up
  have wyE : Bdd (MLit E) y := wy.mono up
  have tx := not_top_of_ok wx mlit_not
  have ty := not_top_of_ok wy mlit_not
  have plain : Elixir.Module.Types.Descr.«opt_map_intersection/3» (D m) x y (.map S) =
      Elixir.Module.Types.Descr.«map_intersection/2» x y →
      ∃ r, Elixir.Module.Types.Descr.«opt_map_intersection/3» (D m) x y (.map S) = .ok r ∧
        ∀ nx ny, LitsLe nx x → LitsLe ny y → LitsLe (3 * (nx + ny) + 3) r := by
    intro e
    obtain ⟨r, hr, keep, -⟩ := inter_ok wxE wyE
    exact ⟨r, by rw [e, map_intersection_bdd (not_top_of_ok wxE mlit_not) (not_top_of_ok wyE mlit_not), hr],
      fun _ _ lx ly => (litsLe_op (fun ok => keep ok) lx ly).mono (by omega)⟩
  have plainEq := fun h3 h4 h5 => plain (opt_map_inter_plain_eqG (d := D m) (S := .map S) tx ty h3 h4 h5)
  have xAtom : ∀ {s : String}, x = .atom s → ∃ r, Elixir.Module.Types.Descr.«opt_map_intersection/3» (D m) x y (.map S) =
      .ok r ∧ ∀ nx ny, LitsLe nx x → LitsLe ny y → LitsLe (3 * (nx + ny) + 3) r := fun e => by
    subst e
    exact plainEq (fun _ _ _ _ _ _ e _ => by cases e) (fun _ _ _ _ _ _ _ _ _ e _ => by cases e)
      (fun _ _ _ _ _ _ _ _ _ _ e => by cases e)
  have yAtom : ∀ {s : String}, y = .atom s → ∃ r, Elixir.Module.Types.Descr.«opt_map_intersection/3» (D m) x y (.map S) =
      .ok r ∧ ∀ nx ny, LitsLe nx x → LitsLe ny y → LitsLe (3 * (nx + ny) + 3) r := fun e => by
    subst e
    exact plainEq (fun _ _ _ _ _ _ _ e => by cases e) (fun _ _ _ _ _ _ _ _ _ _ e => by cases e)
      (fun _ _ _ _ _ _ _ _ _ e _ => by cases e)
  rcases wx.shape with ex | ex | ⟨k₁, a₁, b₁, rfl⟩ | ⟨h₁, lit₁, c₁, u₁, d₁, rfl⟩
  · exact xAtom ex
  · exact xAtom ex
  all_goals rcases wy.shape with ey | ey | ⟨k₂, a₂, b₂, rfl⟩ | ⟨h₂, lit₂, c₂, u₂, d₂, rfl⟩
  all_goals try exact yAtom ey
  -- two leaves
  · obtain ⟨r, run, lr⟩ := leaf_inter_lits ef inc tin nin (m := m) (by omega) ((Bdd.leaf_iff).mp wx) ((Bdd.leaf_iff).mp wy) S oe
    exact ⟨r, run, fun _ _ _ _ => lr.mono (by omega)⟩
  -- a leaf and a node
  · have lx := (Bdd.leaf_iff).mp wx
    obtain ⟨l, rfl, g, sl, nl, op, -⟩ := mlit_leaf lx
    rcases g with rfl | rfl | ⟨dl, rfl, -⟩
    · have ne : l ≠ [] := fun e => nl ⟨rfl, e⟩
      obtain ⟨r, hr, kr⟩ := push_lits ef (show K + 1 ≤ m by omega) (up _ lx) (op rfl) wyE
      refine ⟨r, ?_, fun _ _ _ ⟨U, lU, wU⟩ => ⟨_, by simp; omega, kr U wU⟩⟩
      rw [opt_map_inter_push_lG (fun e => ne (fieldsTerm_eq_nil.mp e))]
      exact hr
    · obtain ⟨r, run, lr⟩ := closed_lits ef inc tin nin (m := m) hm lx wy S _ (fun n a => by
        rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_map_intersection/3-fun-0-/2».pure]; rfl) oe
      exact ⟨r, by rw [opt_map_inter_closed_lG]; exact run, fun _ _ _ ly => (lr _ ly).mono (by omega)⟩
    · exact plainEq (fun _ _ _ _ _ _ _ e => by simp at e)
        (fun _ tg _ _ _ _ _ _ htg e _ => by
          obtain ⟨-, e₂, -⟩ := tuple3_eq e
          rcases htg with rfl | rfl <;> simp [fieldsTerm_ne_atom] at e₂)
        (fun _ _ _ _ _ _ _ _ _ _ e => by simp at e)
  -- a node and a leaf
  · have ly := (Bdd.leaf_iff).mp wy
    obtain ⟨l, rfl, g, sl, nl, op, -⟩ := mlit_leaf ly
    rcases g with rfl | rfl | ⟨dl, rfl, -⟩
    · have ne : l ≠ [] := fun e => nl ⟨rfl, e⟩
      obtain ⟨r, hr, kr⟩ := push_lits ef (show K + 1 ≤ m by omega) (up _ ly) (op rfl) wxE
      refine ⟨r, ?_, fun _ _ ⟨U, lU, wU⟩ _ => ⟨_, by simp; omega, kr U wU⟩⟩
      rw [opt_map_inter_push_rG (fun e => ne (fieldsTerm_eq_nil.mp e))]
      exact hr
    · obtain ⟨r, run, lr⟩ := closed_lits ef inc tin nin (m := m) hm ly wx S _ (fun n a => by
        rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_map_intersection/3-fun-1-/2».pure]; rfl) oe
      exact ⟨r, by rw [opt_map_inter_closed_rG]; exact run, fun _ _ lx _ => (lr _ lx).mono (by omega)⟩
    · exact plainEq (fun _ _ _ _ _ _ e _ => by simp at e) (fun _ _ _ _ _ _ _ _ _ e _ => by simp at e)
        (fun _ tg _ _ _ _ _ _ htg e _ => by
          obtain ⟨-, e₂, -⟩ := tuple3_eq e
          rcases htg with rfl | rfl <;> simp [fieldsTerm_ne_atom] at e₂)
  -- two nodes
  · exact plainEq (fun _ _ _ _ _ _ e _ => by simp at e) (fun _ _ _ _ _ _ _ _ _ e _ => by simp at e)
      (fun _ _ _ _ _ _ _ _ _ e _ => by simp at e)

/-- Optimized intersections of map types hold the maps of both, with a number of literals bounded by those of their
operands. -/
theorem opt_map_inter_valL (ef : OptBase E V den K) (inc : ∀ {a}, Ein a → E a) (tin : Ein (.atom "term"))
    (nin : Ein (.map [])) {m : Nat} (hm : K + 3 ≤ m) {x y : Term} (fx : MField Ein x)
    (fy : MField Ein y) (S : List (Term × Term))
    (oe : OptSeen (OptIAt Ein Ein E V den K) S "map_intersection" (MLit Ein) (MLit Ein)) :
    ∃ r, Elixir.Module.Types.Descr.«opt_map_intersection/3» (D m) x y (.map S) = .ok r ∧ MField E r ∧
      (∀ nx ny, LitsLe nx x → LitsLe ny y → LitsLe (3 * (nx + ny) + 3) r) ∧
      ∀ w, denMF E den r w = (denMF E den x w && denMF E den y w) := by
  obtain ⟨r, run, fr, sem⟩ := opt_map_inter_val ef inc tin nin hm fx fy S oe
  obtain ⟨r', run', lr⟩ := opt_map_inter_lits ef inc tin nin hm fx fy S oe
  rw [run] at run'
  cases run'
  exact ⟨r, run, fr, lr, sem⟩

end Elixir.STTDescrProofsTest.Nest
