module

public import Erlang.program
public import RecNodes

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The checks on types nested over a group are exact at every depth: the nested types under the deep invariant of
literals that cover both the group and the given types make semantic classes with finitely many seen keys. -/

/-- Contractive equations give a group that terminates its checks, under a deep invariant that also covers the given
terms. -/
theorem group_ok_ext {k : Int} {S : List (Term × Term)} {A : List Term} {F : Prop} (env : EnvOk F S A) {n : Term}
    (hn : VarOf S n) (extra : List Term) :
    ∃ L N, GroupOk (groupNodes k S A n) L N 3 ∧ ∀ t ∈ extra, HashD N (· ∈ L) t := by
  obtain ⟨T, term, -⟩ := unfolded_term_fields
  obtain ⟨T', tail, -⟩ := tail_term
  obtain ⟨h₀, leaf⟩ := leaf_new_term
  let Ts : List Term := groupNodes k S A n ++ (groupArgs A n).map (expOf k S A) ++
    [.map T, .map T', .tuple #[.integer h₀, .atom "open", Term.list [.atom "term"]]] ++ extra
  obtain ⟨L, N₀, hTs, hL⟩ := closed_list id Ts fun t _ => exists_closed t
  let N := max N₀ (2 ^ 32)
  have up : ∀ {t}, HashD N₀ (· ∈ L) t → HashD N (· ∈ L) t := fun h => closed_mono (fun _ m => m) (Nat.le_max_left _ _) h
  have inTs : ∀ t ∈ Ts, HashD N (· ∈ L) t := fun t m => up (hTs t m)
  refine ⟨L, N, ⟨Nat.le_max_right _ _, Nat.le_refl _, fun t m => up (hL t m), fun v hv => ?_, fun T₁ h₁ => ?_,
    fun T₁ h₁ => ?_, fun nd mnd => ?_⟩, fun t mt => inTs t (by simp [Ts, mt])⟩
  · rw [leaf] at hv; cases hv
    exact (hashD_tuple3.mp (inTs _ (by simp [Ts]))).2.2.2 h₀ rfl
  · rw [term] at h₁; cases h₁; exact inTs _ (by simp [Ts])
  · have := (h₁ (D 0)).symm.trans (tail (D 0)); cases this; exact inTs _ (by simp [Ts])
  · obtain ⟨a, ma, rfl⟩ := List.mem_map.mp mnd
    have spec := expOf_spec (k := k) env hn ma
    have mT : ∀ t, t ∈ groupNodes k S A n ++ (groupArgs A n).map (expOf k S A) → t ∈ Ts := fun t m => by
      simp only [Ts, List.mem_append]; exact Or.inl (Or.inl (by simpa using m))
    have hr := inTs (expOf k S A a) (mT _ (List.mem_append_right _ (List.mem_map.mpr ⟨a, ma, rfl⟩)))
    refine ⟨⟨_, _, _, rfl⟩, Or.inr (Or.inr ⟨k, a, S, rfl⟩), inTs _ (mT _ (List.mem_append_left _ mnd)),
      expOf k S A a, spec.2, hr, ?_⟩
    rcases spec.1 with e | ⟨R, e, nR⟩
    · exact Or.inl e
    · refine Or.inr ⟨R, e, ?_⟩
      rw [e] at hr
      refine NestFields.mono (fun x ⟨hx, hd⟩ => ⟨hd, ?_⟩) (nest_hashD nR hr)
      rcases hx with hx | ⟨b, mb, -, nb, rfl⟩
      · exact Or.inl hx
      · exact Or.inr (List.mem_map.mpr ⟨b, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨mb, by simpa using nb⟩), rfl⟩)


/-! The plain operations keep the deep invariant of operands whose unfoldings keep it. -/

/-- Operands under the deep invariant whose unfoldings (other than the top type's) are maps under it. -/
def HU (N : Nat) (L : List Term) (a : Term) : Prop :=
  HashD N (· ∈ L) a ∧ (a ≠ .atom "term" → ∃ A, (∀ m, 3 ≤ m → Unf (D m) a A) ∧ HashD N (· ∈ L) (.map A) ∧
    mapLookup A (.atom "dynamic") = Option.none ∧
    (a ≠ .map [] → Term.compare (Term.fuel a (.map [])) a (.map []) ≠ .eq))

theorem hashD_none {N : Nat} {L : List Term} : HashD N (· ∈ L) (.map []) := hashD_map.mpr fun e me => by simp at me

section
variable {N : Nat} {L : List Term} (hN : 2 ^ 32 ≤ N)
  (hLeaf : ∀ v, Elixir.Module.Types.Descr.«bdd_leaf_new/2» (.atom "open") (Term.list [.atom "term"]) = .ok v → v ∈ L)
  (hT : ∀ T, Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T) → HashD N (· ∈ L) (.map T))
include hN hLeaf hT

omit hT in
theorem hu_inter {K : Nat} (hK : 3 ≤ K) {a b c : Term} (ha : HU N L a) (hb : HU N L b)
    (runc : ∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c) : HashD N (· ∈ L) c := by
  by_cases ta : a = .atom "term"
  · subst ta
    have e := (runc K (Nat.le_refl _)).symm.trans (by unfold Elixir.Module.Types.Descr.«bare_intersection/2»; rfl)
    cases e; exact hb.1
  by_cases tb : b = .atom "term"
  · subst tb
    have e := (runc K (Nat.le_refl _)).symm.trans (inter_term_right _ _)
    cases e; exact ha.1
  obtain ⟨A, uA, hA, -, -⟩ := ha.2 ta
  obtain ⟨B, uB, hB, -, -⟩ := hb.2 tb
  have run := runc K (Nat.le_refl _)
  rw [unf_inter _ (uA K hK) (uB K hK) ta tb] at run
  exact retD_iff.mp (bare_maps_hashD hN (fun v h => hLeaf v h) K hA hB).2.1 _ run

omit hT in
theorem hu_union {K : Nat} (hK : 3 ≤ K) {a b c : Term} (ha : HU N L a) (hb : HU N L b)
    (runc : ∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_union/2» (D m) a b = .ok c) : HashD N (· ∈ L) c := by
  have same : ∀ {c'}, Elixir.Module.Types.Descr.«bare_union/2» (D K) a b = .ok c' → c = c' := fun h => by
    have e := (runc K (Nat.le_refl _)).symm.trans h; cases e; rfl
  by_cases ta : a = .atom "term"
  · subst ta; obtain rfl := same (union_term_l _ _); exact .atom _
  by_cases tb : b = .atom "term"
  · subst tb; obtain rfl := same (union_any_term _ _); exact .atom _
  by_cases ea : a = .map []
  · subst ea; obtain rfl := same (union_none_l _ tb); exact hb.1
  obtain ⟨A, uA, hA, sA, na⟩ := ha.2 ta
  by_cases eb : b = .map []
  · subst eb; obtain rfl := same (union_none_r _ ta (na ea)); exact ha.1
  obtain ⟨B, uB, hB, sB, nb⟩ := hb.2 tb
  by_cases ne : A ≠ [] ∧ B ≠ []
  · have run := runc K (Nat.le_refl _)
    rw [unf_union _ (uA K hK) (uB K hK) ta tb ea eb ne.1 ne.2] at run
    exact retD_iff.mp (bare_maps_hashD hN (fun v h => hLeaf v h) K hA hB).1 _ run
  · have run := runc K (Nat.le_refl _)
    rw [unf_union_merge _ (uA K hK) (uB K hK) ta tb ea eb (na ea) (nb eb) sA sB] at run
    exact retD_iff.mp (RetD.mergeWith (cb_union hN (fun v h => hLeaf v h) K) hA hB) _ run

theorem hu_diff {K : Nat} (hK : 3 ≤ K) {a b c : Term} (ha : HU N L a) (hb : HU N L b)
    (runc : ∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b = .ok c) : HashD N (· ∈ L) c := by
  have same : ∀ {c'}, Elixir.Module.Types.Descr.«bare_difference/2» (D K) a b = .ok c' → c = c' := fun h => by
    have e := (runc K (Nat.le_refl _)).symm.trans h; cases e; rfl
  by_cases tb : b = .atom "term"
  · subst tb; obtain rfl := same (diff_term_right _ _); exact hashD_none
  by_cases eb : b = .map []
  · subst eb; obtain rfl := same (diff_none_r _ _); exact ha.1
  obtain ⟨B, uB, hB, sB, -⟩ := hb.2 tb
  by_cases nB : B = []
  · subst nB
    by_cases ta : a = .atom "term"
    · subst ta; obtain rfl := same (diff_term_empty _ (uB K hK) tb eb); exact .atom _
    obtain ⟨A, uA, hA, sA, -⟩ := ha.2 ta
    obtain rfl := same (diff_empty_unf _ (uA K hK) (uB K hK) ta tb eb sA); exact hA
  by_cases ta : a = .atom "term"
  · subst ta
    obtain ⟨T, term, -⟩ := unfolded_term_fields
    have run := runc K (Nat.le_refl _)
    rw [unf_diff_term _ (uB K hK) tb nB, diff_term_dyn _ term nB sB] at run
    exact retD_iff.mp (bare_maps_hashD hN (fun v h => hLeaf v h) K (hT T term) hB).2.2 _ run
  obtain ⟨A, uA, hA, sA, -⟩ := ha.2 ta
  have run := runc K (Nat.le_refl _)
  rw [unf_diff _ (uA K hK) (uB K hK) ta tb eb nB] at run
  exact retD_iff.mp (bare_diff_maps_hashD hN (fun v h => hLeaf v h) K sA sB hA hB) _ run

end


/-! The deep invariant reaches the literal elements of maps over the fields of element types. -/

section
variable {N : Nat} {Lf : Term → Prop} {E : Term → Prop}

theorem mlit_hashD {t : Term} (h : MLit E t) (ht : HashD N Lf t) : MLit (fun e => E e ∧ HashD N Lf e) t := by
  obtain ⟨⟨k, tag, l, rfl, tv, fv⟩, nt, key⟩ := h
  obtain ⟨-, htag, hf, -⟩ := hashD_tuple3.mp ht
  have hf' := hashD_fields_mem hf
  refine ⟨⟨k, tag, l, rfl, ?_, ⟨fun e me => ⟨(fv.1 e me).1, ?_⟩, fv.2⟩⟩, nt, key⟩
  · rcases tv with e | e | ⟨dl, rfl, hd⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr ⟨dl, rfl, ⟨fun e me => ⟨(hd.1 e me).1, (hd.1 e me).2, hashD_fields_mem htag e me⟩, hd.2⟩⟩)
  · obtain ⟨t', o, et, he⟩ := (fv.1 e me).2
    have := hf' e me
    rw [et] at this
    exact ⟨t', o, et, he, (hashD_tuple2.mp this).1⟩

theorem descrC_hashD {Fn : Term → Prop} {M : List (Term × Term)} (sM : DescrC Fn (TField E) (LF E) (MField E) M)
    (hM : HashD N Lf (.map M)) :
    DescrC Fn (TField (fun e => E e ∧ HashD N Lf e)) (LF (fun e => E e ∧ HashD N Lf e))
      (MField (fun e => E e ∧ HashD N Lf e)) M := by
  refine ⟨sM.keys, fun name w hw => ?_⟩
  have hw' := hashD_mapLookup (hashD_map.mp hM) hw
  rcases sM.fields name w hw with ⟨rfl, b⟩ | ⟨rfl, a⟩ | ⟨rfl, f⟩ | ⟨rfl, l⟩ | ⟨rfl, t⟩ | ⟨rfl, m⟩
  · exact Or.inl ⟨rfl, b⟩
  · exact Or.inr (Or.inl ⟨rfl, a⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, f⟩))
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, (bdd_hashD l hw').mono fun t ⟨⟨k, a, b, et, ha, hb⟩, ht⟩ => ?_⟩)))
    subst et
    obtain ⟨-, h1, h2, -⟩ := hashD_tuple3.mp ht
    exact ⟨k, a, b, rfl, ⟨ha, h1⟩, ⟨hb, h2⟩⟩
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))))
    rcases t with top | wb
    · exact Or.inl top
    · exact Or.inr ((bdd_hashD wb hw').mono fun t ⟨⟨to, key⟩, ht⟩ => ⟨tupleOk_hashD to ht, key⟩)
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩))))
    rcases m with top | wb
    · exact Or.inl top
    · exact Or.inr ((bdd_hashD wb hw').mono fun t ⟨ml, ht⟩ => mlit_hashD ml ht)

end

theorem tail_unf_run {m : Nat} {e : Term} {A : List (Term × Term)} (u : Unf (D m) e A) (te : e ≠ .atom "term") :
    Elixir.Module.Types.Descr.«list_tail_unfold/1» (D m) e = .ok (.map (noList A)) := by
  rcases u with ⟨rfl, -⟩ | rfl | ⟨⟨x, y, z, rfl⟩, r, ra, rr⟩
  · exact absurd rfl te
  · exact tail_map _ _
  · rw [Elixir.Module.Types.Descr.«list_tail_unfold/1».eq_def]
    rcases rr with ⟨rfl, ta⟩ | rfl <;>
      simp [*, unfold_map, unfold_term, Erlang.maps.«remove/2», noList]

theorem td_le {Fn : Term → Prop} {Nd L : List Term} {N n : Nat} {x : Term} :
    ∀ k, TD Fn Nd L N n x → TD Fn Nd L N (n + k) x
  | 0, h => h
  | k + 1, h => Or.inl (td_le k h)


/-! The types nested over a group by depth, under the deep invariant. -/

def TDH (Nd L : List Term) (N n : Nat) (x : Term) : Prop := TD FunTop Nd L N n x ∧ HashD N (· ∈ L) x

section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp)
include g no

theorem exp_hashD {nd : Term} (mn : nd ∈ Nd) : HashD N (· ∈ L) (exp nd) := by
  obtain ⟨-, -, -, r, run, hr, -⟩ := g.nodes nd mn
  have := (run 3 (Nat.le_refl _)).symm.trans (no.run nd mn 3 (Nat.le_refl _)); cases this; exact hr

theorem tdh_hu {n K' : Nat} (gc : GClass FunTop Nd (TD FunTop Nd L N n) exp K') {x : Term} (h : TDH Nd L N n x) :
    HU N L x := by
  refine ⟨h.2, fun nt => ?_⟩
  obtain ⟨A, uA, sA, -⟩ := eld_unf gc h.1 nt
  refine ⟨A, uA, ?_, sA.static, fun ne => eld_ne_none gc h.1 nt ne⟩
  rcases uA 3 (Nat.le_refl _) with ⟨e, -⟩ | e | ⟨⟨x', y, z, e⟩, r, ra, rr⟩
  · exact absurd e nt
  · subst e; exact h.2
  · have mn : x ∈ Nd := by
      rcases gc.cases h.1 with h' | h' | ⟨M, h', -⟩
      · rw [e] at h'; cases h'
      · exact h'
      · rw [e] at h'; cases h'
    have er := ra.symm.trans (gc.run x mn 3 (Nat.le_refl _)); cases er
    rcases rr with ⟨-, ta⟩ | rr
    · exact g.term A ta
    · rw [← rr]; exact exp_hashD g no mn

/-- The types nested over a group to some depth, under the deep invariant, make a semantic class. -/
theorem gclassH {n K' : Nat} (gc : GClass FunTop Nd (TD FunTop Nd L N n) exp K') :
    GClass FunTop Nd (TDH Nd L N n) exp K' := by
  have hK := gc.hK
  have inter : ∀ {a b}, TDH Nd L N n a → TDH Nd L N n b → ∃ c, TDH Nd L N n c ∧ ∀ m, K' ≤ m →
      Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c := fun ha hb =>
    let ⟨c, hc, run⟩ := gc.inter ha.1 hb.1
    ⟨c, ⟨hc, hu_inter g.hN g.leaf hK (tdh_hu g no gc ha) (tdh_hu g no gc hb) run⟩, run⟩
  exact {
    fn := funTop_class
    shape := gc.shape
    distinct := gc.distinct
    expd := fun nd mn => ⟨⟨(gc.expd nd mn).1, exp_hashD g no mn⟩, (gc.expd nd mn).2⟩
    run := gc.run
    cases := fun {x} h => by
      rcases gc.cases h.1 with h' | h' | ⟨M, rfl, sM⟩
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr ⟨M, rfl, descrC_hashD sM h.2⟩)
    node := fun nd mn => ⟨gc.node nd mn, (g.nodes nd mn).2.2.1⟩
    hK := hK
    inter := inter
    union := fun ha hb =>
      let ⟨c, hc, run⟩ := gc.union ha.1 hb.1
      ⟨c, ⟨hc, hu_union g.hN g.leaf hK (tdh_hu g no gc ha) (tdh_hu g no gc hb) run⟩, run⟩
    diff := fun ha hb =>
      let ⟨c, hc, run⟩ := gc.diff ha.1 hb.1
      ⟨c, ⟨hc, hu_diff g.hN g.leaf g.term hK (tdh_hu g no gc ha) (tdh_hu g no gc hb) run⟩, run⟩
    ops := ElemOk.restrict gc.ops (fun h => h.1) ⟨gc.ops.term, .atom _⟩ ⟨gc.ops.none, hashD_none⟩ inter
    jops := ElemDisj.restrict gc.jops (fun h => h.1)
    tail := fun {e} he => by
      obtain ⟨e', run, he'⟩ := gc.tail he.1
      refine ⟨e', run, he', ?_⟩
      by_cases te : e = .atom "term"
      · subst te
        obtain ⟨T, rT, -⟩ := tail_term
        have := (run K' (Nat.le_refl _)).symm.trans (rT _); cases this
        exact g.tail T rT
      · obtain ⟨A, uA, hA, -, -⟩ := (tdh_hu g no gc he).2 te
        have := (run K' (Nat.le_refl _)).symm.trans (tail_unf_run (uA K' hK) te); cases this
        exact hashD_map.mpr ((hashD_map.mp hA).sub fun _ me => (List.mem_filter.mp me).1) }

/-- The seen keys of the checks on the types nested over a group, under the deep invariant, are finitely many. -/
theorem univH {n K' : Nat} (gc : GClass FunTop Nd (TD FunTop Nd L N n) exp K') :
    GUniv Nd (TDH Nd L N n) (univ Nd L N) (HashD N (· ∈ L)) where
  node := fun _ mn => univ_node mn
  kind := fun fx lz hx => lazy_univ fx lz hx
  disj := fun fx fy lz hx hy => lazy_disj_univ fx fy lz hx hy
  inter := fun {_ _ _ _ M} _ _ hx hy _ run _ =>
    (kind3_hashD g.hN (fun v h => g.leaf v h) M).2.1 _ _ _ _ run (.atom _) hx hy
  diff := fun {_ _ _ _ M} _ _ hx hy _ run _ =>
    (kind3_hashD g.hN (fun v h => g.leaf v h) M).2.2 _ _ _ _ run (.atom _) hx hy
  unf := fun {a A} ha uA {name x} hx => by
    by_cases ta : a = .atom "term"
    · subst ta
      rcases uA 3 (Nat.le_refl _) with ⟨-, t⟩ | h | ⟨⟨x, y, z, h⟩, -⟩
      · exact hashD_mapLookup (hashD_map.mp (g.term A t)) hx
      · cases h
      · cases h
    obtain ⟨A', uA', hA', -⟩ := (tdh_hu g no gc ha).2 ta
    obtain rfl := unf_det (uA 3 (Nat.le_refl _)) (uA' 3 (Nat.le_refl _))
    exact hashD_mapLookup (hashD_map.mp hA') hx
  top := fun {T} t => by
    obtain ⟨T', t', sT⟩ := unfC_term (Fn := FunTop) (e0_term g) (e0_shape no) rfl
    rw [t] at t'; cases t'
    refine ⟨?_, g.term T t⟩
    have h0 : TD FunTop Nd L N 0 (.map T) := ⟨g.term T t, Or.inr (Or.inr ⟨T, rfl, sT⟩)⟩
    simpa using td_le n h0

end

/-- Contractive equations without function constructors, whose arguments compare equal only when equal: for any
finitely many given terms, there is a deep invariant covering them such that, at every nesting depth, from some call
depth, at the empty seen set, emptiness, subtyping and disjointness checks on the types nested over the group under
the invariant decide what values they hold. -/
theorem depth_exact {k : Int} {S : List (Term × Term)} {A : List Term} (env : EnvOk False S A) {n : Term}
    (hn : VarOf S n) (dis : ArgsDistinct A n) (extra : List Term) :
    ∃ L N, (∀ t ∈ extra, HashD N (· ∈ L) t) ∧ ∀ d, ∃ K,
      ElemSemS (TDH (groupNodes k S A n) L N d) K GW
        (gdw (TDH (groupNodes k S A n) L N d) (groupNodes k S A n) nodeExp) (· = []) ∧
      ElemDisjSem (TDH (groupNodes k S A n) L N d) K GW
        (gdw (TDH (groupNodes k S A n) L N d) (groupNodes k S A n) nodeExp) (· = []) := by
  obtain ⟨L, N, g, hx⟩ := group_ok_ext (k := k) env hn extra
  have no := nodesOk_of env hn dis g
  refine ⟨L, N, hx, fun d => ?_⟩
  obtain ⟨K', gc, -⟩ := gclass_depth g no d
  exact ⟨_, group_exact_nil (gclassH g no gc) (univH g no gc)⟩

end Elixir.STTDescrProofsTest.Nest
