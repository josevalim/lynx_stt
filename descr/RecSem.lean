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

/-- Semantic element types of a group: the top type, its nodes, and maps over the fields of the semantic layer whose
literals hold basic types and nodes, under the deep invariant. -/
def ELd (Nd L : List Term) (N : Nat) (x : Term) : Prop :=
  HashD N (· ∈ L) x ∧ (x = .atom "term" ∨ x ∈ Nd ∨
    ∃ M, x = .map M ∧ DescrC (FunA (E0 Nd L N)) (TField (E0 Nd L N)) (LF (E0 Nd L N)) (MField (E0 Nd L N)) M)

section
variable {Nd L : List Term} {N : Nat}

theorem e0_eld {e : Term} (h : E0 Nd L N e) : ELd Nd L N e := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with (rfl | ⟨X, rfl, v⟩) | mn
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨X, rfl, valid_descrC v⟩)
  · exact Or.inr (Or.inl mn)

/-- Semantic element types are element types of the termination layer. -/
theorem eld_el {x : Term} (h : ELd Nd L N x) : EL Nd L N x := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with rfl | mn | ⟨M, rfl, sM⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl mn)
  · exact Or.inr (Or.inr ⟨M, rfl, descr_nestFields sM⟩)

end

/-- What the semantics of a group needs of its nodes: they have the shape of nodes, nodes equal by comparison are
equal, and nodes expand to semantic types that are not nodes. -/
structure NodesOk (Nd L : List Term) (N : Nat) (exp : Term → Term) : Prop where
  shape : ∀ n ∈ Nd, IsNode n
  distinct : ∀ n ∈ Nd, ∀ n' ∈ Nd, Term.compare (Term.fuel n n') n n' = .eq → n = n'
  expd : ∀ n ∈ Nd, ELd Nd L N (exp n) ∧ exp n ∉ Nd
  run : ∀ n ∈ Nd, ∀ m, 3 ≤ m → Elixir.Module.Types.Descr.«expand_node/1» (D m) n = .ok (exp n)

section
variable {Nd L : List Term} {N : Nat} {exp : Term → Term} (no : NodesOk Nd L N exp)
include no

theorem term_notin : Term.atom "term" ∉ Nd := fun m => by
  obtain ⟨k, x, S, e⟩ := no.shape _ m; cases e

theorem map_notin (X : List (Term × Term)) : Term.map X ∉ Nd := fun m => by
  obtain ⟨k, x, S, e⟩ := no.shape _ m; cases e

/-- Types equal by comparison hold the same well-formed values. -/
theorem gdw_resp {e e' : Term} (he : ELd Nd L N e) (he' : ELd Nd L N e')
    (c : Term.compare (Term.fuel e e') e e' = .eq) (w : GW) (d : gdw (E0 Nd L N) Nd exp e' w) :
    gdw (E0 Nd L N) Nd exp e w := by
  rcases he.2 with rfl | mn | ⟨A, rfl, sA⟩
  · exact gden_term (term_notin no) w.1
  · obtain ⟨k, x, S, rfl⟩ := no.shape e mn
    obtain ⟨b₀, b₁, b₂, rfl, -, -, -⟩ := tuple3_cmp c
    have mn' : Term.tuple #[b₀, b₁, b₂] ∈ Nd := by
      rcases he'.2 with h | h | ⟨B, h, -⟩
      · cases h
      · exact h
      · cases h
    rw [no.distinct _ mn _ mn' c]; exact d
  · rcases he'.2 with rfl | mn' | ⟨B, rfl, sB⟩
    · rw [Term.compare_step] at c; simp [Compare.compareStep] at c
    · obtain ⟨k, x, S, rfl⟩ := no.shape _ mn'
      rw [Term.compare_step] at c; simp [Compare.compareStep] at c
    · rw [gdw_denD _ _ _ (map_notin no A), denD_map]
      rw [gdw_denD _ _ _ (map_notin no B), denD_map] at d
      rw [descr_congr (FV := FVal (E0 Nd L N) (gdw (E0 Nd L N) Nd exp)) (kindsCongr _ _ tlw) (fun f => FunA.funF f) sA sB c
        _ _ (gptW _ _ _ w).2.2]
      exact d

end


section
variable {Nd L : List Term} {N : Nat} {exp : Term → Term} (no : NodesOk Nd L N exp)
include no

/-- The literal elements of the group satisfy what the semantics of literals need. -/
theorem e0Base : ElemBase (E0 Nd L N) (gdw (E0 Nd L N) Nd exp) where
  term := ⟨.atom _, Or.inl (Or.inl rfl)⟩
  den_term := fun w => gden_term (term_notin no) w.1
  resp := fun _ _ w he he' c d => gdw_resp no (e0_eld he) (e0_eld he') c w d
  shape := fun {a} ha => by
    rcases ha.2 with (rfl | ⟨X, rfl, -⟩) | mn
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨X, rfl⟩)
    · exact Or.inr (Or.inr (no.shape a mn))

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

section
variable {Nd L : List Term} {N : Nat} {exp : Term → Term} (no : NodesOk Nd L N exp)
include no

/-- The plain operations of the fields of the group. -/
theorem groupOps (K : Nat) : KindsOps K (TField (E0 Nd L N)) (LF (E0 Nd L N)) (MField (E0 Nd L N))
    (ValT (E0 Nd L N) (gdw (E0 Nd L N) Nd exp)) (ValLN (E0 Nd L N) (gdw (E0 Nd L N) Nd exp) tlw)
    (ValMN (E0 Nd L N) (gdw (E0 Nd L N) Nd exp)) :=
  ⟨tupleOps K (e0Base no).toLitOk,
    listOps K (e0Base no) ⟨⟨[⟨.atm .nil, wf_atm _⟩], ⟨.atm .nil, wf_atm _⟩⟩, by simp, by simp [tlw, GVal.IsList]⟩,
    mapOps K⟩

end


section
variable {Nd L : List Term} {N : Nat} {exp : Term → Term} (no : NodesOk Nd L N exp)
include no

/-- The unfolded top type holds every well-formed value. -/
theorem gdw_unfolded_term {T : List (Term × Term)} (term : Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T))
    (w : GW) : gdw (E0 Nd L N) Nd exp (.map T) w ∧
      DescrC (FunA (E0 Nd L N)) (TField (E0 Nd L N)) (LF (E0 Nd L N)) (MField (E0 Nd L N)) T := by
  obtain ⟨T', term', sT, -, -, all⟩ := termC (FV := FVal (E0 Nd L N) (gdw (E0 Nd L N) Nd exp)) (groupOps no 0)
    (Fn := FunA (E0 Nd L N)) funA_top
  rw [term] at term'; cases term'
  refine ⟨?_, sT⟩
  rw [gdw_denD _ _ _ (map_notin no T), denD_map]
  exact all _ (gptW _ _ _ w).2.1 _ (gptW _ _ _ w).2.2

/-- Semantic types other than the top type unfold to maps over the semantic fields holding the same values. -/
theorem eld_unf {a : Term} (ha : ELd Nd L N a) (nt : a ≠ .atom "term") :
    ∃ A, (∀ m, 3 ≤ m → Unf (D m) a A) ∧
      DescrC (FunA (E0 Nd L N)) (TField (E0 Nd L N)) (LF (E0 Nd L N)) (MField (E0 Nd L N)) A ∧
      (∀ w, gdw (E0 Nd L N) Nd exp a w ↔ gdw (E0 Nd L N) Nd exp (.map A) w) := by
  obtain ⟨T, term, -⟩ := unfolded_term_fields
  rcases ha.2 with rfl | mn | ⟨M, rfl, sM⟩
  · exact absurd rfl nt
  · obtain ⟨he, ne⟩ := no.expd a mn
    have tr : IsTriple a := let ⟨k, x, S, e⟩ := no.shape a mn; ⟨_, _, _, e⟩
    rcases he.2 with h | h | ⟨R, h, sR⟩
    · refine ⟨T, fun m hm => Or.inr (Or.inr ⟨tr, _, no.run a mn m hm, Or.inl ⟨h, term⟩⟩),
        (gdw_unfolded_term no term (⟨GVal.atm .nil, wf_atm _⟩)).2, fun w => ?_⟩
      rw [gdw, gden_node mn ne, h]
      exact ⟨fun _ => (gdw_unfolded_term no term w).1, fun _ => gden_term (term_notin no) w.1⟩
    · exact absurd h ne
    · refine ⟨R, fun m hm => Or.inr (Or.inr ⟨tr, _, no.run a mn m hm, Or.inr h⟩), sR, fun w => ?_⟩
      rw [gdw, gden_node mn ne, h]; rfl
  · exact ⟨M, fun m _ => Or.inr (Or.inl rfl), sM, fun w => Iff.rfl⟩

end

end Elixir.STTDescrProofsTest.Nest
