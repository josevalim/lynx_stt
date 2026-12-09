module

public import Erlang.program
public import RecValue

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The semantics of the element types of a recursive group: values are the well-formed values `GW`, and types hold
them by `gdw`, with nodes holding what their expansions hold. -/

/-- Basic types: maps of bitmap and atom fields, over any fields. -/
theorem valid_descrC {Fn TF LF MF : Term → Prop} {X : List (Term × Term)} (v : Valid X) : DescrC Fn TF LF MF X := by
  have b := (Valid.basic v).1
  refine ⟨fun q hq => ?_, fun name w hw => ?_⟩
  · rcases v.keys q hq with rfl | rfl <;> exact ⟨_, by simp [names], rfl⟩
  · rcases v.keys _ (by rw [hw]; rfl) with e | e <;> simp only [Term.atom.injEq] at e <;> subst e
    · exact Or.inl ⟨rfl, v.bitmap w hw⟩
    · obtain ⟨fa, q, hq⟩ := b.atom w hw
      exact Or.inr (Or.inl ⟨rfl, fa, q, by simpa [amem, hw] using hq⟩)


/-! The plain operations of the structural kinds, from what literals need of element types. -/

section
variable {V : Type} {E : Term → Prop} {den : Term → V → Prop} {tl : V → Prop}

theorem tupleOps (K : Nat) (b : LitOk E den) : KindOps K "tuple" (TField E) (ValT E den) where
  resp := valT_respT
  wit := ⟨_, [], rfl⟩
  top := fun t ht => by
    rcases ht with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨-, rfl⟩ | ⟨h, _⟩ <;> try simp at h
    exact ⟨Or.inl ⟨_, rfl⟩, lh_top_leaf _, fun p _ => by rw [dn_tuple, denO_top]⟩
  congr := fun fx fx' e p ⟨v, hv⟩ => by
    rw [dn_tuple, dn_tuple, hv]
    exact denO_congr tlit_not fx fx' e (valT_resp v)
  union := fun fx fy => by
    obtain ⟨w, run, fw, sem, le⟩ := tuple_union_lh (den := den) fx fy
    exact ⟨w, fun m _ => by simp [Elixir.Module.Types.Descr.«bare_union/3», run], fw,
      fun p ⟨v, hv⟩ => by rw [dn_tupleT hv, dn_tupleT hv, dn_tupleT hv, sem], le⟩
  inter := fun fx fy => by
    obtain ⟨w, run, fw, sem, le⟩ := tuple_inter_lh (den := den) fx fy
    refine ⟨w, fun m _ => by simp [Elixir.Module.Types.Descr.«bare_intersection/3», run], fun _ => ⟨fw, le⟩,
      fun p ⟨v, hv⟩ => ?_⟩
    cases k : kept (.atom "tuple", w)
    · rw [keptO_false k, dn_none, dn_tupleT hv, dn_tupleT hv, ← sem,
        dropped_bdd (by rw [kept_name]; exact k) (tfield_nz fw), denTF_bot]
    · rw [keptO_true k, dn_tupleT hv, dn_tupleT hv, dn_tupleT hv, sem]
  diff := fun fx fy => by
    obtain ⟨w, run, fw, sem, le⟩ := tuple_diff_lh b fx fy
    refine ⟨w, fun m _ => by simp [Elixir.Module.Types.Descr.«bare_difference/3», run], fun k => ⟨fw, le (kept_ne_bot k)⟩,
      fun p ⟨v, hv⟩ => ?_⟩
    cases k : kept (.atom "tuple", w)
    · rw [keptO_false k, dn_none, dn_tupleT hv, dn_tupleT hv, ← sem,
        dropped_bdd (by rw [kept_name]; exact k) (tfield_nz fw), denTF_bot]
    · rw [keptO_true k, dn_tupleT hv, dn_tupleT hv, dn_tupleT hv, sem]

theorem listOps (K : Nat) (b : ElemBase E den) (wit : ∃ v, ListVal tl v) : KindOps K "list" (LF E) (ValLN E den tl) where
  resp := fun _ ⟨v, _, e⟩ => e ▸ valL_resp v
  wit := let ⟨v, hv⟩ := wit; ⟨_, v, hv, rfl⟩
  top := fun t ht => by
    rcases ht with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨-, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> try simp at h
    exact ⟨Bdd.leaf_iff.mpr ⟨_, _, _, rfl, b.term, b.term⟩, lh_leaf_list,
      fun p _ => by simp [dn_list, denL, isListTop]⟩
  congr := fun fx fx' e p ⟨v, _, hv⟩ => by
    rw [dn_listL b fx hv, dn_listL b fx' hv]
    exact nl_dL_resp fx e v
  union := fun fx fy => by
    obtain ⟨w, run, fw, sem, le⟩ := nl_bare_union b fx fy
    exact ⟨w, fun m _ => run _, fw, fun p ⟨v, _, hv⟩ => by
      rw [dn_listL b fw hv, dn_listL b fx hv, dn_listL b fy hv, sem], le⟩
  inter := fun fx fy => by
    obtain ⟨w, run, fw, sem, le⟩ := nl_bare_inter b fx fy
    refine ⟨w, fun m _ => run _, fun _ => ⟨fw, le⟩, fun p ⟨v, _, hv⟩ => ?_⟩
    cases k : kept (.atom "list", w)
    · rw [keptO_false k, dn_none, dn_listL b fx hv, dn_listL b fy hv, ← sem,
        dropped_bdd (by rw [kept_name]; exact k) (lf_nz fw), nl_dL_bot]
    · rw [keptO_true k, dn_listL b fw hv, dn_listL b fx hv, dn_listL b fy hv, sem]
  diff := fun {x y} fx fy => by
    obtain ⟨w, run, fw, sem, le⟩ := nl_bare_diff b fx fy
    refine ⟨w, fun m _ => run _, fun k => ⟨fw, le (kept_ne_bot k)⟩, fun p ⟨v, _, hv⟩ => ?_⟩
    cases k : kept (.atom "list", w)
    · rw [keptO_false k, dn_none, dn_listL b fx hv, dn_listL b fy hv, ← sem,
        dropped_bdd (by rw [kept_name]; exact k) (lf_nz fw), nl_dL_bot]
    · rw [keptO_true k, dn_listL b fw hv, dn_listL b fx hv, dn_listL b fy hv, sem]

theorem mapOps (K : Nat) : KindOps K "map" (MField E) (ValMN E den) where
  resp := fun _ ⟨w, e⟩ => e ▸ valM_resp w
  wit := ⟨_, fun _ => none, rfl⟩
  top := fun t ht => by
    rcases ht with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨-, rfl⟩ <;> try simp at h
    exact ⟨Or.inl ⟨_, rfl⟩, lh_top_leaf _, fun p _ => by rw [dn_map, denO_top]⟩
  congr := fun fx fx' e p ⟨w, hw⟩ => by
    rw [dn_mapW hw, dn_mapW hw]
    exact denMF_resp fx fx' e w
  union := fun fx fy => by
    obtain ⟨r, run, fr, sem, le⟩ := map_field_union (den := den) fx fy
    exact ⟨r, fun m _ => run _, fr, fun p ⟨w, hw⟩ => by rw [dn_mapW hw, dn_mapW hw, dn_mapW hw, sem], le⟩
  inter := fun fx fy => by
    obtain ⟨r, run, fr, sem, le⟩ := map_field_inter (den := den) fx fy
    refine ⟨r, fun m _ => run _, fun _ => ⟨fr, le⟩, fun p ⟨w, hw⟩ => ?_⟩
    cases k : kept (.atom "map", r)
    · rw [keptO_false k, dn_none, dn_mapW hw, dn_mapW hw, ← sem,
        dropped_bdd (by rw [kept_name]; exact k) (mfield_nz fr), denMF_bot]
    · rw [keptO_true k, dn_mapW hw, dn_mapW hw, dn_mapW hw, sem]
  diff := fun fx fy => by
    obtain ⟨r, run, fr, sem, le⟩ := map_field_diff (den := den) fx fy
    refine ⟨r, fun m _ => run _, fun k => ⟨fr, le (kept_ne_bot k)⟩, fun p ⟨w, hw⟩ => ?_⟩
    cases k : kept (.atom "map", r)
    · rw [keptO_false k, dn_none, dn_mapW hw, dn_mapW hw, ← sem,
        dropped_bdd (by rw [kept_name]; exact k) (mfield_nz fr), denMF_bot]
    · rw [keptO_true k, dn_mapW hw, dn_mapW hw, dn_mapW hw, sem]

end

theorem DescrC.mono_fun {Fn Fn' TF LF MF : Term → Prop} {X : List (Term × Term)} (sX : DescrC Fn TF LF MF X)
    (h : ∀ {x}, Fn x → Fn' x) : DescrC Fn' TF LF MF X :=
  ⟨sX.keys, fun name w hw => (sX.fields name w hw).imp id fun r => r.imp id fun r => r.imp (fun ⟨e, f⟩ => ⟨e, h f⟩) id⟩

/-- Semantic element types of a group: the top type, its nodes, and maps over the fields of the semantic layer whose
literals hold basic types and nodes, under the deep invariant. -/
def ELd (Fn : Term → Prop) (Nd L : List Term) (N : Nat) (x : Term) : Prop :=
  HashD N (· ∈ L) x ∧ (x = .atom "term" ∨ x ∈ Nd ∨
    ∃ M, x = .map M ∧ DescrC Fn (TField (E0 Nd L N)) (LF (E0 Nd L N)) (MField (E0 Nd L N)) M)

section
variable {Fn : Term → Prop} {Nd L : List Term} {N : Nat}

theorem e0_eld {e : Term} (h : E0 Nd L N e) : ELd Fn Nd L N e := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with (rfl | ⟨X, rfl, v⟩) | mn
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨X, rfl, valid_descrC v⟩)
  · exact Or.inr (Or.inl mn)

/-- Semantic element types are element types of the termination layer. -/
theorem eld_el (hf : ∀ {x}, Fn x → FunA (E0 Nd L N) x) {x : Term} (h : ELd Fn Nd L N x) : EL Nd L N x := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with rfl | mn | ⟨M, rfl, sM⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl mn)
  · exact Or.inr (Or.inr ⟨M, rfl, descr_nestFields (sM.mono_fun hf)⟩)

end

/-- What the function fields of the semantic types need: plain operations, the top function type, and being function
types of the literal elements. -/
structure FunClass (E Fn : Term → Prop) : Prop where
  ops : FunCOps 1 Fn True
  top : Fn funTopT
  funA : ∀ {x}, Fn x → FunA E x

/-- What the semantics of a group needs of its nodes: their function fields make a class, they have the shape of
nodes, nodes equal by comparison are equal, and nodes expand to semantic types that are not nodes. -/
structure NodesOk (Fn : Term → Prop) (Nd L : List Term) (N : Nat) (exp : Term → Term) : Prop where
  fn : FunClass (E0 Nd L N) Fn
  shape : ∀ n ∈ Nd, IsNode n
  distinct : ∀ n ∈ Nd, ∀ n' ∈ Nd, Term.compare (Term.fuel n n') n n' = .eq → n = n'
  expd : ∀ n ∈ Nd, ELd Fn Nd L N (exp n) ∧ exp n ∉ Nd
  run : ∀ n ∈ Nd, ∀ m, 3 ≤ m → Elixir.Module.Types.Descr.«expand_node/1» (D m) n = .ok (exp n)

/-- A semantic class of types over a group: the top type, the group's nodes, and maps whose literals hold types of the
class, closed under the plain operations, whose checks run from call depth `K`. Nodes have the shape of nodes, are
equal when equal by comparison, and expand to types of the class that are not nodes. -/
structure GClass (Fn : Term → Prop) (Nd : List Term) (Ty : Term → Prop) (exp : Term → Term) (K : Nat) : Prop where
  fn : FunClass Ty Fn
  shape : ∀ n ∈ Nd, IsNode n
  distinct : ∀ n ∈ Nd, ∀ n' ∈ Nd, Term.compare (Term.fuel n n') n n' = .eq → n = n'
  expd : ∀ n ∈ Nd, Ty (exp n) ∧ exp n ∉ Nd
  run : ∀ n ∈ Nd, ∀ m, 3 ≤ m → Elixir.Module.Types.Descr.«expand_node/1» (D m) n = .ok (exp n)
  cases : ∀ {x}, Ty x → x = .atom "term" ∨ x ∈ Nd ∨ ∃ M, x = .map M ∧ DescrC Fn (TField Ty) (LF Ty) (MField Ty) M
  node : ∀ n ∈ Nd, Ty n
  hK : 3 ≤ K
  inter : ∀ {a b}, Ty a → Ty b → ∃ c, Ty c ∧ ∀ m, K ≤ m →
    Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c
  union : ∀ {a b}, Ty a → Ty b → ∃ c, Ty c ∧ ∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_union/2» (D m) a b = .ok c
  diff : ∀ {a b}, Ty a → Ty b → ∃ c, Ty c ∧ ∀ m, K ≤ m →
    Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b = .ok c
  ops : ElemOk Ty K
  jops : ElemDisj Ty K
  tail : ∀ {e}, Ty e → ∃ e', (∀ m, K ≤ m → Elixir.Module.Types.Descr.«list_tail_unfold/1» (D m) e = .ok e') ∧ Ty e'

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {exp : Term → Term} {K : Nat} (gc : GClass Fn Nd Ty exp K)
include gc

theorem term_notin : Term.atom "term" ∉ Nd := fun m => by
  obtain ⟨k, x, S, e⟩ := gc.shape _ m; cases e

theorem map_notin (X : List (Term × Term)) : Term.map X ∉ Nd := fun m => by
  obtain ⟨k, x, S, e⟩ := gc.shape _ m; cases e

/-- Types equal by comparison hold the same well-formed values. -/
theorem gdw_resp {e e' : Term} (he : Ty e) (he' : Ty e')
    (c : Term.compare (Term.fuel e e') e e' = .eq) (w : GW) (d : gdw Ty Nd exp e' w) :
    gdw Ty Nd exp e w := by
  rcases gc.cases he with rfl | mn | ⟨A, rfl, sA⟩
  · exact gden_term (term_notin gc) w.1
  · obtain ⟨k, x, S, rfl⟩ := gc.shape e mn
    obtain ⟨b₀, b₁, b₂, rfl, -, -, -⟩ := tuple3_cmp c
    have mn' : Term.tuple #[b₀, b₁, b₂] ∈ Nd := by
      rcases gc.cases he' with h | h | ⟨B, h, -⟩
      · cases h
      · exact h
      · cases h
    rw [gc.distinct _ mn _ mn' c]; exact d
  · rcases gc.cases he' with rfl | mn' | ⟨B, rfl, sB⟩
    · rw [Term.compare_step] at c; simp [Compare.compareStep] at c
    · obtain ⟨k, x, S, rfl⟩ := gc.shape _ mn'
      rw [Term.compare_step] at c; simp [Compare.compareStep] at c
    · rw [gdw_denD _ _ _ (map_notin gc A), denD_map]
      rw [gdw_denD _ _ _ (map_notin gc B), denD_map] at d
      rw [descr_congr (FV := FVal Ty (gdw Ty Nd exp)) (kindsCongr _ _ tlw) (fun f => gc.fn.ops.funF f) sA sB c
        _ _ (gptW _ _ _ w).2.2]
      exact d

/-- The types of the class satisfy what the semantics of literals need of their elements. -/
theorem tyBase : ElemBase Ty (gdw Ty Nd exp) where
  term := gc.ops.term
  den_term := fun w => gden_term (term_notin gc) w.1
  resp := fun _ _ w he he' c d => gdw_resp gc he he' c w d
  shape := fun {a} ha => by
    rcases gc.cases ha with rfl | mn | ⟨X, rfl, -⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (gc.shape a mn))
    · exact Or.inr (Or.inl ⟨X, rfl⟩)

end


/-- The plain operations of function fields over any element types. -/
theorem funOps {E : Term → Prop} (K : Nat) : FunCOps (K + 1) (FunA E) True where
  funF := FunA.funF
  union := fun {x y} hx hy m w hm run => by
    obtain ⟨w', run', fw, le⟩ := funA_union hx hy
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [run'] at run; cases run
    exact ⟨fw, fun _ => le⟩
  inter := fun {x y} hx hy m w hm run kw => by
    obtain ⟨w', run', k⟩ := funA_inter hx hy
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [run'] at run; cases run
    exact ⟨(k kw).1, fun _ => (k kw).2⟩
  diff := fun {x y} hx hy m w hm run kw => by
    obtain ⟨w', run', k⟩ := funA_diff hx hy
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [run'] at run; cases run
    exact ⟨(k kw).1, fun _ => (k kw).2⟩

/-- The function fields of any element types. -/
theorem funA_class {E : Term → Prop} : FunClass E (FunA E) := ⟨funOps 0, funA_top, id⟩

/-- The plain operations of fields over element types of any shape, with any values: what closure under the plain
operations needs. -/
theorem shapeOps {E : Term → Prop} (et : E (.atom "term"))
    (shape : ∀ {a}, E a → a = .atom "term" ∨ (∃ X, a = .map X) ∨ IsNode a) (K : Nat) :
    KindsOps K (TField E) (LF E) (MField E) (ValT E (fun (_ : Term) (_ : Unit) => True))
      (ValLN E (fun (_ : Term) (_ : Unit) => True) (fun _ => False)) (ValMN E (fun (_ : Term) (_ : Unit) => True)) :=
  ⟨tupleOps K ⟨et, fun _ => trivial, fun _ _ _ _ _ _ _ => trivial⟩,
    listOps K { term := et, den_term := fun _ => trivial, resp := fun _ _ _ _ _ _ _ => trivial, shape := shape }
      ⟨⟨[()], ()⟩, by simp, fun h => h⟩,
    mapOps K⟩

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {exp : Term → Term} {K : Nat} (gc : GClass Fn Nd Ty exp K)
include gc

/-- The plain operations of the fields of the class. -/
theorem groupOps (K' : Nat) : KindsOps K' (TField Ty) (LF Ty) (MField Ty)
    (ValT Ty (gdw Ty Nd exp)) (ValLN Ty (gdw Ty Nd exp) tlw) (ValMN Ty (gdw Ty Nd exp)) :=
  ⟨tupleOps K' (tyBase gc).toLitOk,
    listOps K' (tyBase gc) ⟨⟨[⟨.atm .nil, wf_atm _⟩], ⟨.atm .nil, wf_atm _⟩⟩, by simp, by simp [tlw, GVal.IsList]⟩,
    mapOps K'⟩

/-- The unfolded top type holds every well-formed value. -/
theorem gdw_unfolded_term {T : List (Term × Term)} (term : Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T))
    (w : GW) : gdw Ty Nd exp (.map T) w ∧ DescrC Fn (TField Ty) (LF Ty) (MField Ty) T := by
  obtain ⟨T', term', sT, -, -, all⟩ := termC (FV := FVal Ty (gdw Ty Nd exp)) (groupOps gc 0)
    (Fn := Fn) gc.fn.top
  rw [term] at term'; cases term'
  refine ⟨?_, sT⟩
  rw [gdw_denD _ _ _ (map_notin gc T), denD_map]
  exact all _ (gptW _ _ _ w).2.1 _ (gptW _ _ _ w).2.2

/-- Types of the class other than the top type unfold to maps over the fields of the class holding the same values. -/
theorem eld_unf {a : Term} (ha : Ty a) (nt : a ≠ .atom "term") :
    ∃ A, (∀ m, 3 ≤ m → Unf (D m) a A) ∧ DescrC Fn (TField Ty) (LF Ty) (MField Ty) A ∧
      (∀ w, gdw Ty Nd exp a w ↔ gdw Ty Nd exp (.map A) w) := by
  obtain ⟨T, term, -⟩ := unfolded_term_fields
  rcases gc.cases ha with rfl | mn | ⟨M, rfl, sM⟩
  · exact absurd rfl nt
  · obtain ⟨he, ne⟩ := gc.expd a mn
    have tr : IsTriple a := let ⟨k, x, S, e⟩ := gc.shape a mn; ⟨_, _, _, e⟩
    rcases gc.cases he with h | h | ⟨R, h, sR⟩
    · refine ⟨T, fun m hm => Or.inr (Or.inr ⟨tr, _, gc.run a mn m hm, Or.inl ⟨h, term⟩⟩),
        (gdw_unfolded_term gc term (⟨GVal.atm .nil, wf_atm _⟩)).2, fun w => ?_⟩
      rw [gdw, gden_node mn ne, h]
      exact ⟨fun _ => (gdw_unfolded_term gc term w).1, fun _ => gden_term (term_notin gc) w.1⟩
    · exact absurd h ne
    · refine ⟨R, fun m hm => Or.inr (Or.inr ⟨tr, _, gc.run a mn m hm, Or.inr h⟩), sR, fun w => ?_⟩
      rw [gdw, gden_node mn ne, h]; rfl
  · exact ⟨M, fun m _ => Or.inr (Or.inl rfl), sM, fun w => Iff.rfl⟩

theorem gdw_map_iff {X : List (Term × Term)} (w : GW) :
    gdw Ty Nd exp (.map X) w ↔
      dn (gptW Ty Nd exp w).1.1 (mapLookup X (.atom (gptW Ty Nd exp w).1.1)) (gptW Ty Nd exp w).1.2 = Bool.true := by
  rw [gdw_denD _ _ _ (map_notin gc X), denD_map]

/-- Intersections of types of the class are types of the class holding the values of both. -/
theorem eld_inter {a b : Term} (ha : Ty a) (hb : Ty b) :
    ∃ c, Ty c ∧ (∀ m, K + 3 ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c) ∧
      ∀ w, gdw Ty Nd exp c w ↔ gdw Ty Nd exp a w ∧ gdw Ty Nd exp b w := by
  have hK := gc.hK
  obtain ⟨c, hc, runc⟩ := gc.inter ha hb
  refine ⟨c, hc, fun m hm => runc m (by omega), ?_⟩
  by_cases ta : a = .atom "term"
  · subst ta
    have e := (runc K (Nat.le_refl _)).symm.trans (by unfold Elixir.Module.Types.Descr.«bare_intersection/2»; rfl)
    cases e
    exact fun w => ⟨fun h => ⟨gden_term (term_notin gc) w.1, h⟩, fun h => h.2⟩
  by_cases tb : b = .atom "term"
  · subst tb
    have e := (runc K (Nat.le_refl _)).symm.trans (inter_term_right _ _)
    cases e
    exact fun w => ⟨fun h => ⟨h, gden_term (term_notin gc) w.1⟩, fun h => h.1⟩
  obtain ⟨A, uA, sA, eA⟩ := eld_unf gc ha ta
  obtain ⟨B, uB, sB, eB⟩ := eld_unf gc hb tb
  obtain ⟨I, runI, -, semI, -⟩ := descr_inter (FV := FVal Ty (gdw Ty Nd exp))
    (groupOps gc 1) gc.fn.ops (m := K + 2) (by omega) sA sB
  have e₁ : Elixir.Module.Types.Descr.«bare_intersection/2» (D (K + 3)) a b = .ok (.map I) := by
    rw [unf_inter _ (uA _ (by omega)) (uB _ (by omega)) ta tb]; exact runI
  have e₂ := runc (K + 3) (by omega)
  rw [e₁] at e₂; cases e₂
  intro w
  rw [eA, eB, gdw_map_iff gc, gdw_map_iff gc, gdw_map_iff gc, semI _ _ (gptW _ _ _ w).2.2, Bool.and_eq_true]

end


theorem DescrC.congr {Fn TF LF MF : Term → Prop} {X Y : List (Term × Term)} (sY : DescrC Fn TF LF MF Y)
    (h : ∀ q, mapLookup X q = mapLookup Y q) : DescrC Fn TF LF MF X :=
  ⟨fun q hq => sY.keys q (by rw [← h]; exact hq), fun name w hw => sY.fields name w (by rw [← h]; exact hw)⟩

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {exp : Term → Term} {K : Nat} (gc : GClass Fn Nd Ty exp K)
include gc

theorem gdw_none (w : GW) : ¬gdw Ty Nd exp (.map []) w := by
  rw [gdw_map_iff gc]; simp [mapLookup, dn_none]

theorem gdw_lookup_congr {X Y : List (Term × Term)} (h : ∀ q, mapLookup X q = mapLookup Y q) (w : GW) :
    gdw Ty Nd exp (.map X) w ↔ gdw Ty Nd exp (.map Y) w := by
  rw [gdw_map_iff gc, gdw_map_iff gc, h]

theorem eld_ne_none {a : Term} (ha : Ty a) (nt : a ≠ .atom "term") (ne : a ≠ .map []) :
    Term.compare (Term.fuel a (.map [])) a (.map []) ≠ .eq := by
  rcases gc.cases ha with rfl | mn | ⟨M, rfl, -⟩
  · exact absurd rfl nt
  · obtain ⟨k, x, S, rfl⟩ := gc.shape _ mn; exact triple_ne_none
  · exact map_ne_none fun e => ne (by rw [e])

/-- Unions of types of the class are types of the class holding the values of either. -/
theorem eld_union {a b : Term} (ha : Ty a) (hb : Ty b) :
    ∃ c, Ty c ∧ (∀ m, K + 3 ≤ m → Elixir.Module.Types.Descr.«bare_union/2» (D m) a b = .ok c) ∧
      ∀ w, gdw Ty Nd exp c w ↔ gdw Ty Nd exp a w ∨ gdw Ty Nd exp b w := by
  have hK := gc.hK
  have tt := fun w => gden_term (E := Ty) (exp := exp) (term_notin gc) w
  obtain ⟨c, hc, runc⟩ := gc.union ha hb
  refine ⟨c, hc, fun m hm => runc m (by omega), ?_⟩
  have same : ∀ {c'}, Elixir.Module.Types.Descr.«bare_union/2» (D K) a b = .ok c' → c = c' := fun h => by
    have e := (runc K (Nat.le_refl _)).symm.trans h; cases e; rfl
  by_cases ta : a = .atom "term"
  · subst ta; obtain rfl := same (union_term_l _ _)
    exact fun w => ⟨fun _ => Or.inl (tt w.1), fun _ => tt w.1⟩
  by_cases tb : b = .atom "term"
  · subst tb; obtain rfl := same (union_any_term _ _)
    exact fun w => ⟨fun _ => Or.inr (tt w.1), fun _ => tt w.1⟩
  by_cases ea : a = .map []
  · subst ea; obtain rfl := same (union_none_l _ tb)
    exact fun w => ⟨Or.inr, fun h => h.elim (fun h' => absurd h' (gdw_none gc w)) id⟩
  by_cases eb : b = .map []
  · subst eb; obtain rfl := same (union_none_r _ ta (eld_ne_none gc ha ta ea))
    exact fun w => ⟨Or.inl, fun h => h.elim id (fun h' => absurd h' (gdw_none gc w))⟩
  obtain ⟨A, uA, sA, eA⟩ := eld_unf gc ha ta
  obtain ⟨B, uB, sB, eB⟩ := eld_unf gc hb tb
  by_cases ne : A ≠ [] ∧ B ≠ []
  · obtain ⟨U, runU, -, semU, -⟩ := descr_union (FV := FVal Ty (gdw Ty Nd exp))
      (groupOps gc 1) gc.fn.ops (m := K + 2) (by omega) sA sB
    have e₁ : Elixir.Module.Types.Descr.«bare_union/2» (D (K + 3)) a b = .ok (.map U) := by
      rw [unf_union _ (uA _ (by omega)) (uB _ (by omega)) ta tb ea eb ne.1 ne.2]; exact runU
    have e₂ := runc (K + 3) (by omega)
    rw [e₁] at e₂; cases e₂
    intro w
    rw [eA, eB, gdw_map_iff gc, gdw_map_iff gc, gdw_map_iff gc, semU _ _ (gptW _ _ _ w).2.2, Bool.or_eq_true]
  · have eAB : A = [] ∨ B = [] := by
      by_cases hA0 : A = []
      · exact Or.inl hA0
      · exact Or.inr (Classical.byContradiction fun hB0 => ne ⟨hA0, hB0⟩)
    have mrun : (Erlang.maps.«merge_with/3» (D (K + 3)) (.function false "Elixir.Module.Types.Descr" "bare_union" 3 #[])
        (.map A) (.map B) : Except Exception Term) = .ok (.map (mergeList (fun _ _ _ => .nil) A B)) :=
      merge_with_eq _ _ _ _ A B _ (fun e me v hv => by
        rcases eAB with h | h
        · subst h; simp [mapLookup] at hv
        · subst h; simp at me)
    have e₁ : Elixir.Module.Types.Descr.«bare_union/2» (D (K + 3)) a b =
        .ok (.map (mergeList (fun _ _ _ => .nil) A B)) := by
      rw [unf_union_merge _ (uA _ (by omega)) (uB _ (by omega)) ta tb ea eb (eld_ne_none gc ha ta ea)
        (eld_ne_none gc hb tb eb) sA.static sB.static]
      exact mrun
    have e₂ := runc (K + 3) (by omega)
    rw [e₁] at e₂; cases e₂
    intro w
    rw [eA, eB]
    rcases eAB with h | h
    · subst h
      rw [gdw_lookup_congr gc (mergeList_nil_lookup _ B)]
      exact ⟨Or.inr, fun h => h.elim (fun h' => absurd h' (gdw_none gc w)) id⟩
    · subst h
      rw [mergeList_nil_right]
      exact ⟨Or.inl, fun h => h.elim id (fun h' => absurd h' (gdw_none gc w))⟩

end


/-- Differences of static maps, when the right one is not empty, are their dynamic differences. -/
theorem diff_maps_dyn (d : Dispatcher) {A B : List (Term × Term)} (sA : mapLookup A (.atom "dynamic") = Option.none)
    (sB : mapLookup B (.atom "dynamic") = Option.none) (nB : B ≠ []) :
    Elixir.Module.Types.Descr.«bare_difference/2» d (.map A) (.map B) =
      Elixir.Module.Types.Descr.«dynamic_difference/3» d (.map A) (.map B)
        (.function false "Elixir.Module.Types.Descr" "bare_difference" 3 #[]) := by
  unfold Elixir.Module.Types.Descr.«bare_difference/2»
  simp [Erlang.erlang.«==/2», unfold_map, static_map sA, static_map sB, map_ne_none nB, Lynx.Except.guard,
    Lynx.Except.orElse, isMember]

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {exp : Term → Term} {K : Nat} (gc : GClass Fn Nd Ty exp K)
include gc

/-- Differences of types of the class are types of the class holding the values of the first and not the second. -/
theorem eld_diff {a b : Term} (ha : Ty a) (hb : Ty b) :
    ∃ c, Ty c ∧ (∀ m, K + 3 ≤ m → Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b = .ok c) ∧
      ∀ w, gdw Ty Nd exp c w ↔ gdw Ty Nd exp a w ∧ ¬gdw Ty Nd exp b w := by
  have hK := gc.hK
  have tt := fun w => gden_term (E := Ty) (exp := exp) (term_notin gc) w
  obtain ⟨c, hc, runc⟩ := gc.diff ha hb
  refine ⟨c, hc, fun m hm => runc m (by omega), ?_⟩
  have same : ∀ {c'}, Elixir.Module.Types.Descr.«bare_difference/2» (D (K + 3)) a b = .ok c' → c = c' := fun h => by
    have e := (runc (K + 3) (by omega)).symm.trans h; cases e; rfl
  by_cases tb : b = .atom "term"
  · subst tb; obtain rfl := same (diff_term_right _ _)
    exact fun w => ⟨fun h => absurd h (gdw_none gc w), fun h => absurd (tt w.1) h.2⟩
  by_cases eb : b = .map []
  · subst eb; obtain rfl := same (diff_none_r _ _)
    exact fun w => ⟨fun h => ⟨h, gdw_none gc w⟩, fun h => h.1⟩
  obtain ⟨B, uB, sB, eB⟩ := eld_unf gc hb tb
  by_cases nB : B = []
  · subst nB
    have nb : ∀ w, ¬gdw Ty Nd exp b w := fun w h => gdw_none gc w ((eB w).mp h)
    by_cases ta : a = .atom "term"
    · subst ta; obtain rfl := same (diff_term_empty _ (uB _ (by omega)) tb eb)
      exact fun w => ⟨fun _ => ⟨tt w.1, nb w⟩, fun _ => tt w.1⟩
    obtain ⟨A, uA, sA, eA⟩ := eld_unf gc ha ta
    obtain rfl := same (diff_empty_unf _ (uA _ (by omega)) (uB _ (by omega)) ta tb eb sA.static)
    exact fun w => ⟨fun h => ⟨(eA w).mpr h, nb w⟩, fun h => (eA w).mp h.1⟩
  have semO : ∀ {A : List (Term × Term)}, DescrC Fn (TField Ty) (LF Ty) (MField Ty) A →
      ∃ O, Elixir.Module.Types.Descr.«bare_difference/2» (D (K + 3)) (.map A) (.map B) = .ok (.map O) ∧
        ∀ w, gdw Ty Nd exp (.map O) w ↔ gdw Ty Nd exp (.map A) w ∧ ¬gdw Ty Nd exp (.map B) w := by
    intro A sA
    obtain ⟨O, runO, -, semO, -⟩ := descr_diff (FV := FVal Ty (gdw Ty Nd exp))
      (groupOps gc 1) gc.fn.ops (m := K + 1) (by omega) sA sB
    refine ⟨O, runO, fun w => ?_⟩
    rw [gdw_map_iff gc, gdw_map_iff gc, gdw_map_iff gc, semO _ _ (gptW _ _ _ w).2.2]
    simp [Bool.and_eq_true]
  by_cases ta : a = .atom "term"
  · subst ta
    obtain ⟨T, term, -⟩ := unfolded_term_fields
    obtain ⟨O, runO, sem⟩ := semO (gdw_unfolded_term gc term ⟨GVal.atm .nil, wf_atm _⟩).2
    obtain rfl := same (by
      rw [unf_diff_term _ (uB _ (by omega)) tb nB, diff_term_dyn _ term nB sB.static,
        ← diff_maps_dyn _ (gdw_unfolded_term gc term ⟨GVal.atm .nil, wf_atm _⟩).2.static sB.static nB]
      exact runO)
    intro w
    rw [sem, eB]
    exact ⟨fun h => ⟨tt w.1, h.2⟩, fun h => ⟨(gdw_unfolded_term gc term w).1, h.2⟩⟩
  obtain ⟨A, uA, sA, eA⟩ := eld_unf gc ha ta
  obtain ⟨O, runO, sem⟩ := semO sA
  obtain rfl := same (by rw [unf_diff _ (uA _ (by omega)) (uB _ (by omega)) ta tb eb nB]; exact runO)
  intro w
  rw [sem, eA, eB]

end

end Elixir.STTDescrProofsTest.Nest
