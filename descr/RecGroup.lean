module

public import Erlang.program
public import RecInstance

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The nodes of a group are finitely many: equations hold finitely many constructor arguments (`EnvOk S A`), and
evaluating them only makes nodes of those arguments. -/


/-! The deep invariant of a nested type reaches the elements of its literals. -/

section
variable {N : Nat} {Lf : Term → Prop}

theorem hashD_list_mem : ∀ {l : List Term}, HashD N Lf (Term.list l) → ∀ x ∈ l, HashD N Lf x
  | [], _, x, mx => by simp at mx
  | y :: ys, h, x, mx => by
    cases h with
    | cons _ _ hy hys =>
      rcases List.mem_cons.mp mx with rfl | mx
      · exact hy
      · exact hashD_list_mem hys x mx

theorem hashD_fields_mem {l : List (Term × Term)} (h : HashD N Lf (fieldsTerm l)) : ∀ e ∈ l, HashD N Lf e.2 := by
  intro e me
  have := hashD_list_mem h (.tuple #[e.1, e.2]) (List.mem_map.mpr ⟨e, me, rfl⟩)
  exact (hashD_tuple2.mp this).2

theorem bdd_hashD {ok : Term → Prop} {b : Term} (wb : Bdd ok b) :
    HashD N Lf b → Bdd (fun t => ok t ∧ HashD N Lf t) b := by
  refine Bdd.induction (P := fun ok b => HashD N Lf b → Bdd (fun t => ok t ∧ HashD N Lf t) b) ?_ ?_ ?_ ?_ ok b wb
  · intro _ _; exact Bdd.top
  · intro _ _; exact Bdd.bot
  · intro _ k x y okl h; exact Bdd.leaf_iff.mpr ⟨okl, h⟩
  · intro ok' h lit c u d il okl _ _ _ ic iu id hd
    obtain ⟨-, hl, hc, hu, hd'⟩ := hashD_tuple5.mp hd
    have above : ∀ {z}, Bdd (fun t => Above ok' lit t ∧ HashD N Lf t) z →
        Bdd (Above (fun t => ok' t ∧ HashD N Lf t) lit) z := fun hz => hz.mono fun t h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩
    exact Bdd.node_iff.mpr ⟨il, ⟨okl, hl⟩, above (ic hc), above (iu hu), above (id hd')⟩

variable {E : Term → Prop}

theorem tupleOk_hashD {t : Term} (h : TupleOk E t) (ht : HashD N Lf t) : TupleOk (fun e => E e ∧ HashD N Lf e) t := by
  obtain ⟨⟨k, tag, l, rfl, g, hl⟩, nt⟩ := h
  have hl' := hashD_list_mem (hashD_tuple3.mp ht).2.2.1
  exact ⟨⟨k, tag, l, rfl, g, fun x mx => ⟨hl x mx, hl' x mx⟩⟩, nt⟩

theorem mapOk_hashD {t : Term} (h : MapOk E t) (ht : HashD N Lf t) : MapOk (fun e => E e ∧ HashD N Lf e) t := by
  obtain ⟨⟨k, tag, l, rfl, g, hl⟩, nt⟩ := h
  obtain ⟨-, htag, hf, -⟩ := hashD_tuple3.mp ht
  have hf' := hashD_fields_mem hf
  refine ⟨⟨k, tag, l, rfl, ?_, fun e me => ?_⟩, nt⟩
  · rcases g with e | e | ⟨dl, rfl, hd⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr ⟨dl, rfl, fun e me => ⟨hd e me, hashD_fields_mem htag e me⟩⟩)
  · obtain ⟨t', o, et, he⟩ := hl e me
    have := hf' e me
    rw [et] at this
    exact ⟨t', o, et, he, (hashD_tuple2.mp this).1⟩

theorem nfield_hashD {name : String} {w : Term} (hw : NField E name w) (hd : HashD N Lf w) :
    NField (fun e => E e ∧ HashD N Lf e) name w := by
  rcases hw with b | ⟨e, pos, R, rfl, bR⟩ | ⟨e, f⟩ | ⟨e, f⟩ | ⟨e, f⟩
  · exact Or.inl b
  · have hR := hashD_map.mp (hashD_tuple2.mp hd).2
    refine Or.inr (Or.inl ⟨e, pos, R, rfl, fun q v hv => ?_⟩)
    refine ((bdd_hashD (bR q v hv)) (hashD_mapLookup hR hv)).mono fun t ⟨⟨n, eq, k, args, ret, et, len, ha, hr⟩, ht⟩ => ?_
    subst et
    obtain ⟨-, hargs, hret, -⟩ := hashD_tuple3.mp ht
    exact ⟨n, eq, k, args, ret, rfl, len, fun a ma => ⟨ha a ma, hashD_list_mem hargs a ma⟩, hr, hret⟩
  · refine Or.inr (Or.inr (Or.inl ⟨e, ?_⟩))
    rcases f with top | wb
    · exact Or.inl top
    · exact Or.inr ((bdd_hashD wb hd).mono fun t ⟨h, ht⟩ => tupleOk_hashD h ht)
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨e, ?_⟩)))
    rcases f with top | wb
    · exact Or.inl top
    · exact Or.inr ((bdd_hashD wb hd).mono fun t ⟨h, ht⟩ => mapOk_hashD h ht)
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨e, (bdd_hashD f hd).mono fun t ⟨⟨k, a, b, et, ha, hb⟩, ht⟩ => ?_⟩)))
    subst et
    obtain ⟨-, h1, h2, -⟩ := hashD_tuple3.mp ht
    exact ⟨k, a, b, rfl, ⟨ha, h1⟩, ⟨hb, h2⟩⟩

theorem nest_hashD {M : List (Term × Term)} (nM : NestFields E M) (hM : HashD N Lf (.map M)) :
    NestFields (fun e => E e ∧ HashD N Lf e) M :=
  ⟨nM.keys, fun name w h => nfield_hashD (nM.fields name w h) (hashD_mapLookup (hashD_map.mp hM) h)⟩

end


/-! The group of a node: its nodes are the root and the nodes of the non-basic constructor arguments. -/

open Classical in
/-- The arguments whose nodes the group holds: the root variable and the non-basic constructor arguments. -/
noncomputable def groupArgs (A : List Term) (n : Term) : List Term :=
  .tuple #[.atom "var", n] :: A.filter fun a => !decide (ElemTerm a)

noncomputable def groupNodes (k : Int) (S : List (Term × Term)) (A : List Term) (n : Term) : List Term :=
  (groupArgs A n).map fun a => .tuple #[.integer k, a, .map S]

/-- What a node of the group expands to. -/
def ExpOf (k : Int) (S : List (Term × Term)) (A : List Term) (a r : Term) : Prop :=
  NestC (REl k S A) r ∧ ∀ m, 3 ≤ m → Elixir.Module.Types.Descr.«expand_node/1» (D m) (.tuple #[.integer k, a, .map S]) = .ok r

open Classical in
noncomputable def expOf (k : Int) (S : List (Term × Term)) (A : List Term) (a : Term) : Term :=
  if h : ∃ r, ExpOf k S A a r then Classical.choose h else .nil

theorem expOf_spec {k : Int} {S : List (Term × Term)} {A : List Term} (env : EnvOk S A) {n : Term} (hn : VarOf S n)
    {a : Term} (ma : a ∈ groupArgs A n) : ExpOf k S A a (expOf k S A a) := by
  have syn : Syn (VarOf S) A Bool.true a := by
    rcases List.mem_cons.mp ma with rfl | ma
    · exact .var _ hn
    · exact env.2.1 a (List.mem_filter.mp ma).1
  have ex : ∃ r, ExpOf k S A a r := rexpand_node_run env syn
  simp only [expOf, ex, dif_pos]
  exact Classical.choose_spec ex

/-- Contractive equations, whose nodes do not expand to the empty map, give a group that terminates its checks. -/
theorem group_ok {k : Int} {S : List (Term × Term)} {A : List Term} (env : EnvOk S A) {n : Term} (hn : VarOf S n)
    (ne : ∀ a ∈ groupArgs A n, expOf k S A a ≠ .map []) :
    ∃ L N, GroupOk (groupNodes k S A n) L N 3 := by
  obtain ⟨T, term, -⟩ := unfolded_term_fields
  obtain ⟨T', tail, -⟩ := tail_term
  obtain ⟨h₀, leaf⟩ := leaf_new_term
  let Ts : List Term := groupNodes k S A n ++ (groupArgs A n).map (expOf k S A) ++
    [.map T, .map T', .tuple #[.integer h₀, .atom "open", Term.list [.atom "term"]]]
  obtain ⟨L, N₀, hTs, hL⟩ := closed_list id Ts fun t _ => exists_closed t
  let N := max N₀ (2 ^ 32)
  have up : ∀ {t}, HashD N₀ (· ∈ L) t → HashD N (· ∈ L) t := fun h => closed_mono (fun _ m => m) (Nat.le_max_left _ _) h
  have inTs : ∀ t ∈ Ts, HashD N (· ∈ L) t := fun t m => up (hTs t m)
  refine ⟨L, N, ⟨Nat.le_max_right _ _, Nat.le_refl _, fun t m => up (hL t m), fun v hv => ?_, fun T₁ h₁ => ?_,
    fun T₁ h₁ => ?_, fun nd mnd => ?_⟩⟩
  · rw [leaf] at hv; cases hv
    exact (hashD_tuple3.mp (inTs _ (by simp [Ts]))).2.2.2 h₀ rfl
  · rw [term] at h₁; cases h₁; exact inTs _ (by simp [Ts])
  · have := (h₁ (D 0)).symm.trans (tail (D 0)); cases this; exact inTs _ (by simp [Ts])
  · obtain ⟨a, ma, rfl⟩ := List.mem_map.mp mnd
    have spec := expOf_spec (k := k) env hn ma
    refine ⟨⟨_, _, _, rfl⟩, Or.inr (Or.inr ⟨k, a, S, rfl⟩), inTs _ (List.mem_append_left _ (List.mem_append_left _ mnd)),
      expOf k S A a, spec.2, inTs _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨a, ma, rfl⟩))), ?_⟩
    have hr := inTs (expOf k S A a) (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨a, ma, rfl⟩)))
    rcases spec.1 with e | ⟨R, e, nR⟩
    · exact Or.inl e
    · refine Or.inr ⟨R, e, fun eR => ne a ma (by rw [e, eR]), ?_⟩
      rw [e] at hr
      refine NestFields.mono (fun x ⟨hx, hd⟩ => ⟨hd, ?_⟩) (nest_hashD nR hr)
      rcases hx with hx | ⟨b, mb, -, nb, rfl⟩
      · exact Or.inl hx
      · exact Or.inr (List.mem_map.mpr ⟨b, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨mb, by simpa using nb⟩), rfl⟩)


theorem root_mem {k : Int} {S : List (Term × Term)} {A : List Term} {n : Term} :
    .tuple #[.integer k, .tuple #[.atom "var", n], .map S] ∈ groupNodes k S A n :=
  List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩

/-- Termination of the checks on recursive types: for contractive equations whose nodes do not expand to the empty
map, the element types holding the root node decide emptiness, subtyping, and disjointness at every seen set, with the
same results at every call depth from some `K`. -/
theorem group_terminates {k : Int} {S : List (Term × Term)} {A : List Term} (env : EnvOk S A) {n : Term}
    (hn : VarOf S n) (ne : ∀ a ∈ groupArgs A n, expOf k S A a ≠ .map []) :
    ∃ (E : Term → Prop) (K : Nat), E (.tuple #[.integer k, .tuple #[.atom "var", n], .map S]) ∧ ElemOk E K ∧
      ElemDisj E K := by
  obtain ⟨L, N, g⟩ := group_ok (k := k) env hn ne
  obtain ⟨ops, jops⟩ := totOk_elemOk (group_totOk g)
  exact ⟨_, _, ⟨(g.nodes _ root_mem).2.2.1, Or.inr (Or.inl root_mem)⟩, ops, jops⟩

end Elixir.STTDescrProofsTest.Nest
