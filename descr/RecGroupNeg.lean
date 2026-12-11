module

public import Erlang.program
public import RecGroupLattice
public import PlainTopLaws

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The negation laws for every recursive group. Gradual inputs are gradual types of the group, where negation crosses
the bounds (`gg_neg`). Negatable inputs may hold any function types, so their checks need not be exact: the laws only
need the checks on their element types to run, and the element types of negatable inputs, under the deep invariant
of the group, are types nested over the group (`CN`), whose checks run at every depth (`cn_classOk`). -/

/-! Gradual inputs. -/

section
variable {Nd L : List Term} {N d K : Nat} (pk : GPkg Nd L N d K)
include pk

/-- The upper bound of a gradual type of a group is a static gradual type of the group, its own bounds. -/
theorem gg_upper {a : Term} (ga : GG Nd L N d a) :
    GG Nd L N d (upper a) ∧ lower (upper a) = upper a ∧ upper (upper a) = upper a := by
  rcases gg_cases pk ga with rfl | ⟨X, rfl, h⟩ | ⟨X, rfl, h⟩ | ⟨X, Y, rfl, h, hY⟩
  · exact ⟨gg_term, rfl, rfl⟩
  · rw [upper_static h]; exact ⟨ga, lower_static h, upper_static h⟩
  · rw [upper_dyn h]; exact ⟨gg_term, rfl, rfl⟩
  · have u := ga.up
    rw [upper_dyn h] at u ⊢
    exact ⟨Or.inl ⟨u, Or.inr ⟨Y, rfl, hY⟩⟩, lower_static hY, upper_static hY⟩

theorem gg_inter_neg_lower {a : Term} (ga : GG Nd L N d a) {m : Nat} (hm : K + 4 ≤ m) :
    ∃ n i, Elixir.Module.Types.Descr.«bare_negation/1» (D m) a = .ok n ∧
      Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a n = .ok i ∧
      Elixir.Module.Types.Descr.«lower_bound/1» (D m) i = .ok (lower i) ∧
      Elixir.Module.Types.Descr.«empty?/1» (D m) (lower i) = .ok (.atom "true") := by
  obtain ⟨n, rn, gn, ln, -⟩ := gg_neg pk ga hm
  obtain ⟨i, ri, gi, li, -⟩ := gg_inter pk ga gn hm
  refine ⟨n, i, rn, ri, lower_bound_run gi.shape, ?_⟩
  rw [g_empty1 pk gi.lo (by omega), bp_true.mpr fun w h => ((ln w).mp ((li w).mp h).2) (ga.inv w ((li w).mp h).1)]
  rfl

theorem gg_union_neg_upper {a : Term} (ga : GG Nd L N d a) {m : Nat} (hm : K + 4 ≤ m) :
    ∃ n u, Elixir.Module.Types.Descr.«bare_negation/1» (D m) a = .ok n ∧
      Elixir.Module.Types.Descr.«bare_union/2» (D m) a n = .ok u ∧
      Elixir.Module.Types.Descr.«upper_bound/1» (D m) u = .ok (upper u) ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D m) (.atom "term") (upper u) = .ok (.atom "true") := by
  obtain ⟨n, rn, gn, -, un⟩ := gg_neg pk ga hm
  obtain ⟨u, ru, gu, -, uu⟩ := gg_union pk ga gn hm
  refine ⟨n, u, rn, ru, upper_bound_run gu.ub, ?_⟩
  obtain ⟨gU, lU, uU⟩ := gg_upper pk gu
  have all : GSub Nd L N d (.atom "term") (upper u) := fun w _ => by
    refine (uu w).mpr ?_
    by_cases h : GDen Nd L N d (upper a) w
    · exact Or.inl h
    · exact Or.inr ((un w).mpr fun hl => h (ga.inv w hl))
  exact gg_sub_true pk gg_term gU (by omega) (by rw [lU]; exact all) (by rw [uU]; exact all)

theorem gg_de_morgan_union {a b : Term} (ga : GG Nd L N d a) (gb : GG Nd L N d b) {m : Nat} (hm : K + 4 ≤ m) :
    ∃ u x nl nr y, Elixir.Module.Types.Descr.«bare_union/2» (D m) a b = .ok u ∧
      Elixir.Module.Types.Descr.«bare_negation/1» (D m) u = .ok x ∧
      Elixir.Module.Types.Descr.«bare_negation/1» (D m) a = .ok nl ∧
      Elixir.Module.Types.Descr.«bare_negation/1» (D m) b = .ok nr ∧
      Elixir.Module.Types.Descr.«bare_intersection/2» (D m) nl nr = .ok y ∧
      Elixir.Module.Types.Descr.«equal?/2» (D m) x y = .ok (.atom "true") := by
  obtain ⟨u, ru, gu, lu, uu⟩ := gg_union pk ga gb hm
  obtain ⟨x, rx, gx, lx, ux⟩ := gg_neg pk gu hm
  obtain ⟨nl, rl, gl, ll, ul⟩ := gg_neg pk ga hm
  obtain ⟨nr, rr, gr, lr, ur⟩ := gg_neg pk gb hm
  obtain ⟨y, ry, gy, ly, uy⟩ := gg_inter pk gl gr hm
  refine ⟨u, x, nl, nr, y, ru, rx, rl, rr, ry, gg_eq_true pk gx gy (by omega) (fun w => ?_) (fun w => ?_)⟩
  · rw [lx, uu, ly, ll, lr]; exact not_or
  · rw [ux, lu, uy, ul, ur]; exact not_or

end

/-! Negatable inputs. -/

section
variable {N : Nat} {Lf : Term → Prop}

/-- The deep invariant of a negatable map reaches the elements of its literals. -/
theorem negatable_hashD {E : Term → Prop} {X : List (Term × Term)} (v : Negatable E X) (hX : HashD N Lf (.map X)) :
    Negatable (fun e => E e ∧ HashD N Lf e) X := by
  have hw : ∀ {name : String} {w : Term}, mapLookup X (.atom name) = some w → HashD N Lf w :=
    fun h => hashD_mapLookup (hashD_map.mp hX) h
  refine ⟨v.keys, v.bitmap, v.atom, v.atomUnion, v.funs, v.arities, fun w h => ?_, fun w h => ?_, fun w h => ?_⟩
  · rcases v.lists w h with top | b
    · exact Or.inl top
    · refine Or.inr ((bdd_hashD b (hw h)).mono fun t ⟨⟨lok, k, a, b, et, ha, hb⟩, ht⟩ => ?_)
      subst et
      obtain ⟨-, h₁, h₂, -⟩ := hashD_tuple3.mp ht
      exact ⟨lok, k, a, b, rfl, ⟨ha, h₁⟩, ⟨hb, h₂⟩⟩
  · rcases v.tuples w h with top | b
    · exact Or.inl top
    · exact Or.inr ((bdd_hashD b (hw h)).mono fun t ⟨o, ht⟩ => tupleOk_hashD o ht)
  · rcases v.maps w h with top | b
    · exact Or.inl top
    · exact Or.inr ((bdd_hashD b (hw h)).mono fun t ⟨o, ht⟩ => mapOk_hashD o ht)

end

/-- Maps of fields nested over element types holding the top type are nested fields. -/
theorem nestMap_fields {E : Term → Prop} (hterm : E (.atom "term")) {X : List (Term × Term)} (v : NestMap E X) :
    NestFields E X := by
  refine ⟨v.keys, fun name w h => ?_⟩
  rcases v.keys (.atom name) (by rw [h]; rfl) with e | e | e | e | e | e <;> simp only [Term.atom.injEq] at e <;>
    subst e
  · exact Or.inl ⟨by decide, by decide, by decide, by decide, Or.inl ⟨rfl, v.bitmap w h⟩⟩
  · obtain ⟨p, S, rfl, set⟩ := v.atom w h
    refine Or.inl ⟨by decide, by decide, by decide, by decide, Or.inr (Or.inl ⟨rfl, ⟨p, S, rfl, set⟩, ?_⟩)⟩
    exact atom_nonempty p S fun hp => v.atomUnion S (by subst hp; simpa using h)
  · exact Or.inr (Or.inl ⟨rfl, v.funs w h⟩)
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩)))
    rcases v.lists w h with ⟨k, rfl⟩ | b
    · exact Bdd.leaf_iff.mpr ⟨k, _, _, rfl, hterm, hterm⟩
    · exact b.mono fun x ok => by
        obtain ⟨-, k, a, b, rfl, ha, hb⟩ := ok
        exact ⟨k, a, b, rfl, ha, hb⟩
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, v.tuples w h⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, v.maps w h⟩)))

section
variable {t : Term}

theorem nestG_term : ∀ d, NestG t d (.atom "term")
  | 0 => Or.inl (Or.inl rfl)
  | _ + 1 => Or.inl (Or.inl rfl)

variable {Nd L : List Term} {N K : Nat} (g : GroupOk Nd L N K) (mt : t ∈ Nd)
include g mt

omit g in
/-- The nested types of a recursive node under the deep invariant of its group are types nested over the group. -/
theorem nestG_cn : ∀ (d : Nat) (e : Term), NestG t d e → HashD N (· ∈ L) e → CN Nd L N d e
  | 0, e, h, he => e0_el ⟨he, h.imp id fun (h' : e = t ∧ _) => h'.1 ▸ mt⟩
  | d + 1, e, h, he => by
    rcases h with h | ⟨rfl, -⟩
    rotate_left
    · exact e0_cn (d + 1) ⟨he, Or.inr mt⟩
    rcases h with rfl | ⟨X, rfl, v⟩
    · exact Or.inl rfl
    exact Or.inr (Or.inr ⟨X, rfl, NestFields.mono (fun e h => nestG_cn d e h.1 h.2)
      (nest_hashD (nestMap_fields (nestG_term d) v) he)⟩)

end

/-- The negatable types of the laws with a recursive node: for any inputs, the types nested over the node's group,
under a deep invariant covering the inputs, run their checks, and hold the elements of the negatable inputs. -/
theorem group_negatable {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true) (n : Nat)
    (ins : List Term) : ∃ (E : Term → Prop) (K : Nat), ClassOk E K ∧ ∀ a ∈ ins, Canonical a →
      «negatable?/2» a (.tuple #[.integer n, node]) = .ok Term.true →
      a = .atom "term" ∨ ∃ X, a = .map X ∧ Negatable E X := by
  obtain ⟨k, v, S, A, rfl, env, hn, -⟩ := recursive_node_spec cn rn
  obtain ⟨L, N, g, hx⟩ := group_ok_ext (k := k) env hn ins
  obtain ⟨K, c⟩ := cn_classOk g n
  refine ⟨CN (groupNodes k S A v) L N n, K, c, fun a ma ca h => ?_⟩
  rcases negatable_group cn n a ca h with rfl | ⟨X, rfl, nX⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨X, rfl, (negatable_hashD nX (hx _ ma)).mono fun e h => nestG_cn root_mem n e h.1 h.2⟩

/-! The negation laws on negatable types, given element types whose checks run. -/

section
variable {E : Term → Prop} {K : Nat} (ops : ElemOk E K) (δ : Nat)
include ops

theorem neg_inter_lower_static (hK : K + 2 ≤ δ + 100) {a : Term}
    (h : a = .atom "term" ∨ ∃ X, a = .map X ∧ Negatable E X) :
    (do
      let n ← Elixir.Module.Types.Descr.«bare_negation/1» (D (δ + 100)) a
      let i ← Elixir.Module.Types.Descr.«bare_intersection/2» (D (δ + 100)) a n
      let l ← Elixir.Module.Types.Descr.«lower_bound/1» (D (δ + 100)) i
      Elixir.Module.Types.Descr.«empty?/1» (D (δ + 100)) l) = .ok Term.true := by
  rcases h with rfl | ⟨X, rfl, valid⟩
  · simp [negation_term_none, inter_term_left, lower_bound_run, lower, rmDyn, empty_none]
  by_cases empty : X = []
  · subst empty
    have negation : Elixir.Module.Types.Descr.«bare_negation/1» (D (δ + 100)) (.map []) = .ok (.atom "term") :=
      negation_none_term δ
    have intersection : Elixir.Module.Types.Descr.«bare_intersection/2» (D (δ + 100)) (.map []) (.atom "term") =
        .ok (.map []) := by
      unfold Elixir.Module.Types.Descr.«bare_intersection/2»
      rfl
    simp [negation, intersection, lower_bound_run, lower, rmDyn, empty_none]
  · obtain ⟨N, negation, static, bitmaps, atoms, funs, lists, tuples, maps, -⟩ :=
      negation_fields ops (δ + 98) X valid empty
    obtain ⟨I, run, only⟩ := intersection_disjoint (δ + 99) X N valid static bitmaps atoms
      (fun x y hx hy => funs x y hx hy (δ + 99)) lists tuples maps
    have staticI : mapLookup I (.atom "dynamic") = Option.none := by
      cases h : mapLookup I (.atom "dynamic") with
      | none => rfl
      | some w => rcases only _ _ h with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> simp at e
    simp [negation, run, lower_bound_run, lower, rmDyn_static staticI,
      empty_gone ops (m := δ + 100) (by omega) I only]

theorem union_neg_upper_static (hK : K ≤ δ + 90) {a : Term}
    (h : a = .atom "term" ∨ ∃ X, a = .map X ∧ Negatable E X) :
    (do
      let t ← Elixir.Module.Types.Descr.«term/0»
      let n ← Elixir.Module.Types.Descr.«bare_negation/1» (D (δ + 100)) a
      let u ← Elixir.Module.Types.Descr.«bare_union/2» (D (δ + 100)) a n
      let ub ← Elixir.Module.Types.Descr.«upper_bound/1» (D (δ + 100)) u
      Elixir.Module.Types.Descr.«subtype?/2» (D (δ + 100)) t ub) = .ok Term.true := by
  rcases h with rfl | ⟨X, rfl, valid⟩
  · simp [Elixir.Module.Types.Descr.«term/0», negation_term_none, union_term_l, upper_bound_term, sub_term_term]
  by_cases empty : X = []
  · subst empty
    have negation : Elixir.Module.Types.Descr.«bare_negation/1» (D (δ + 100)) (.map []) = .ok (.atom "term") :=
      negation_none_term δ
    have union : Elixir.Module.Types.Descr.«bare_union/2» (D (δ + 100)) (.map []) (.atom "term") =
        .ok (.atom "term") := by
      unfold Elixir.Module.Types.Descr.«bare_union/2»
      rfl
    simp [Elixir.Module.Types.Descr.«term/0», negation, union, upper_bound_term, sub_term_term]
  · obtain ⟨N, U, negation, union, staticU, sub⟩ := union_negation_covers δ ops hK X valid empty
    simp [Elixir.Module.Types.Descr.«term/0», negation, union, upper_bound_static staticU, sub]

/-- The negation of a negatable type, or of the top type, is a static map of fields or the top type. -/
theorem negation_static_ops {a : Term} (ha : a = .atom "term" ∨ ∃ X, a = .map X ∧ Negatable E X) :
    (∃ N, Elixir.Module.Types.Descr.«bare_negation/1» (D (δ + 100)) a = .ok (.map N) ∧
      mapLookup N (.atom "dynamic") = Option.none) ∨
    Elixir.Module.Types.Descr.«bare_negation/1» (D (δ + 100)) a = .ok (.atom "term") := by
  rcases ha with rfl | ⟨X, rfl, v⟩
  · exact Or.inl ⟨[], negation_term_none _, rfl⟩
  by_cases e : X = []
  · subst e; exact Or.inr (negation_none_term δ)
  obtain ⟨N, neg, sN, -⟩ := sem_neg δ ops.term X v.sem e
  exact Or.inl ⟨N, neg, sN.static⟩

/-- De Morgan's law for any two negatable types or top types. -/
theorem de_morgan_union_static (dops : ElemDiff E K) (hK : K ≤ δ + 90) {l r : Term}
    (hl : l = .atom "term" ∨ ∃ L, l = .map L ∧ Negatable E L)
    (hr : r = .atom "term" ∨ ∃ R, r = .map R ∧ Negatable E R) :
    (do
      let u ← Elixir.Module.Types.Descr.«bare_union/2» (D (δ + 100)) l r
      let a ← Elixir.Module.Types.Descr.«bare_negation/1» (D (δ + 100)) u
      let nl ← Elixir.Module.Types.Descr.«bare_negation/1» (D (δ + 100)) l
      let nr ← Elixir.Module.Types.Descr.«bare_negation/1» (D (δ + 100)) r
      let b ← Elixir.Module.Types.Descr.«bare_intersection/2» (D (δ + 100)) nl nr
      Elixir.Module.Types.Descr.«equal?/2» (D (δ + 100)) a b) = .ok (.atom "true") := by
  rcases hl with rfl | ⟨L, rfl, vL⟩
  · rcases negation_static_ops ops δ hr with ⟨N, neg, sN⟩ | neg
    · simp [union_term_l, negation_term_none, neg, intersection_none_left (δ + 99) N sN, equal_self]
    · simp [union_term_l, negation_term_none, neg, inter_term_right, equal_self]
  rcases hr with rfl | ⟨R, rfl, vR⟩
  · rcases negation_static_ops ops δ (Or.inr ⟨L, rfl, vL⟩) with ⟨N, neg, sN⟩ | neg
    · simp [union_term_r, negation_term_none, neg, intersection_none_static (δ + 99) N sN, equal_self]
    · simp [union_term_r, negation_term_none, neg, inter_term_left, equal_self]
  exact de_morgan_union_law δ ops dops hK L R vL vR

end

/-! The negation laws with a recursive node, for negatable or gradual inputs. -/

section
variable {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true) (n : Nat)
include cn rn

theorem group_inter_neg_law (a : Term) (ca : Canonical a) : ∃ B, ∀ m, B ≤ m →
    («negatable?/2» a (.tuple #[.integer n, node]) = .ok (.atom "true") ∨
      «arrows_gradual?/2» (D m) a (.tuple #[.integer n, node]) = .ok (.atom "true")) →
    (do
      let n ← Elixir.Module.Types.Descr.«bare_negation/1» (D m) a
      let i ← Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a n
      let l ← Elixir.Module.Types.Descr.«lower_bound/1» (D m) i
      Elixir.Module.Types.Descr.«empty?/1» (D m) l) = .ok Term.true := by
  obtain ⟨Nd, L, N, K, pk, gg⟩ := group_inputs cn rn n [a]
  obtain ⟨E, K', c, ng⟩ := group_negatable cn rn n [a]
  refine ⟨K + 4 + K' + 100, fun m hm h => ?_⟩
  rcases h with st | gr
  · obtain ⟨δ, rfl⟩ : ∃ δ, m = δ + 100 := ⟨m - 100, by omega⟩
    exact neg_inter_lower_static c.ops δ (by omega) (ng a (by simp) ca st)
  · obtain ⟨x, i, r₁, r₂, r₃, r₄⟩ := gg_inter_neg_lower pk (gg a (by simp) ca m (by omega) gr) (m := m) (by omega)
    simp [r₁, r₂, r₃, r₄, Term.true]

theorem group_union_neg_law (a : Term) (ca : Canonical a) : ∃ B, ∀ m, B ≤ m →
    («negatable?/2» a (.tuple #[.integer n, node]) = .ok (.atom "true") ∨
      «arrows_gradual?/2» (D m) a (.tuple #[.integer n, node]) = .ok (.atom "true")) →
    (do
      let t ← Elixir.Module.Types.Descr.«term/0»
      let n ← Elixir.Module.Types.Descr.«bare_negation/1» (D m) a
      let u ← Elixir.Module.Types.Descr.«bare_union/2» (D m) a n
      let ub ← Elixir.Module.Types.Descr.«upper_bound/1» (D m) u
      Elixir.Module.Types.Descr.«subtype?/2» (D m) t ub) = .ok Term.true := by
  obtain ⟨Nd, L, N, K, pk, gg⟩ := group_inputs cn rn n [a]
  obtain ⟨E, K', c, ng⟩ := group_negatable cn rn n [a]
  refine ⟨K + 4 + K' + 100, fun m hm h => ?_⟩
  rcases h with st | gr
  · obtain ⟨δ, rfl⟩ : ∃ δ, m = δ + 100 := ⟨m - 100, by omega⟩
    exact union_neg_upper_static c.ops δ (by omega) (ng a (by simp) ca st)
  · obtain ⟨x, u, r₁, r₂, r₃, r₄⟩ := gg_union_neg_upper pk (gg a (by simp) ca m (by omega) gr) (m := m) (by omega)
    simp [Elixir.Module.Types.Descr.«term/0», r₁, r₂, r₃, r₄, Term.true]

theorem group_de_morgan_union_law (l r : Term) (cl : Canonical l) (cr : Canonical r) : ∃ B, ∀ m, B ≤ m →
    ((«negatable?/2» l (.tuple #[.integer n, node]) = .ok (.atom "true") ∧
        «negatable?/2» r (.tuple #[.integer n, node]) = .ok (.atom "true")) ∨
      («arrows_gradual?/2» (D m) l (.tuple #[.integer n, node]) = .ok (.atom "true") ∧
        «arrows_gradual?/2» (D m) r (.tuple #[.integer n, node]) = .ok (.atom "true"))) →
    (do
      let u ← Elixir.Module.Types.Descr.«bare_union/2» (D m) l r
      let a ← Elixir.Module.Types.Descr.«bare_negation/1» (D m) u
      let nl ← Elixir.Module.Types.Descr.«bare_negation/1» (D m) l
      let nr ← Elixir.Module.Types.Descr.«bare_negation/1» (D m) r
      let b ← Elixir.Module.Types.Descr.«bare_intersection/2» (D m) nl nr
      Elixir.Module.Types.Descr.«equal?/2» (D m) a b) = .ok (.atom "true") := by
  obtain ⟨Nd, L, N, K, pk, gg⟩ := group_inputs cn rn n [l, r]
  obtain ⟨E, K', c, ng⟩ := group_negatable cn rn n [l, r]
  refine ⟨K + 4 + K' + 100, fun m hm h => ?_⟩
  rcases h with ⟨sl, sr⟩ | ⟨gl, gr⟩
  · obtain ⟨δ, rfl⟩ : ∃ δ, m = δ + 100 := ⟨m - 100, by omega⟩
    exact de_morgan_union_static c.ops δ c.dops (by omega) (ng l (by simp) cl sl) (ng r (by simp) cr sr)
  · obtain ⟨u, x, nl, nr, y, r₁, r₂, r₃, r₄, r₅, eq⟩ :=
      gg_de_morgan_union pk (gg l (by simp) cl m (by omega) gl) (gg r (by simp) cr m (by omega) gr) (m := m) (by omega)
    simp [r₁, r₂, r₃, r₄, r₅, eq]

end

end Elixir.STTDescrProofsTest.Nest
