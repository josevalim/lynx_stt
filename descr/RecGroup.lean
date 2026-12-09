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

end Elixir.STTDescrProofsTest.Nest
