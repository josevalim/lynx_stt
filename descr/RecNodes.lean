module

public import Erlang.program
public import RecComplete

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The nodes of contractive equations without function constructors satisfy what the semantics of groups needs
(`NodesOk FunTop`): they expand to semantic types, whose function fields are the top function type. -/

/-- Map fields without literals beyond the top map type: equations have no map constructors. -/
abbrev MFTop : Term → Prop := MField (fun _ => False)

/-- What equations without function constructors evaluate to: the top type, or maps whose function and map fields
are top types and whose tuple and list literals hold `E`. -/
def ExpC (E : Term → Prop) (r : Term) : Prop :=
  r = .atom "term" ∨ ∃ X, r = .map X ∧ DescrC FunTop (TField E) (LF E) MFTop X

/-! Maps of one or two fields. -/

section
variable {Fn TF LF MF : Term → Prop}

theorem descrC_one {name : String} {w : Term} (hn : name ∈ names) (h : FieldC Fn TF LF MF name w) :
    DescrC Fn TF LF MF [(.atom name, w)] := by
  refine ⟨fun q hq => ?_, fun name' w' h' => ?_⟩
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hq
    exact ⟨name, hn, (lookup_one hv).1⟩
  · obtain ⟨e, rfl⟩ := lookup_one h'
    simp only [Term.atom.injEq] at e
    subst e
    exact h

theorem descrC_two {n₁ n₂ : String} {w₁ w₂ : Term} (hn₁ : n₁ ∈ names) (hn₂ : n₂ ∈ names)
    (h₁ : FieldC Fn TF LF MF n₁ w₁) (h₂ : FieldC Fn TF LF MF n₂ w₂) :
    DescrC Fn TF LF MF [(.atom n₁, w₁), (.atom n₂, w₂)] := by
  refine ⟨fun q hq => ?_, fun name' w' h' => ?_⟩
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hq
    rcases lookup_two hv with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨n₁, hn₁, rfl⟩
    · exact ⟨n₂, hn₂, rfl⟩
  · rcases lookup_two h' with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> simp only [Term.atom.injEq] at e <;> subst e
    · exact h₁
    · exact h₂

theorem fieldC_llit {E : Term → Prop} {k : Int} {h t : Term} (hh : E h) (ht : E t) :
    FieldC Fn TF (fun x => Bdd (LLit E) x) MF "list" (.tuple #[.integer k, h, t]) :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Bdd.leaf_iff.mpr ⟨k, h, t, rfl, hh, ht⟩⟩)))

end

/-- Tuple literals keyed as Descr keys them are tuple fields. -/
theorem tfield_lit {E : Term → Prop} {k : Int} {t : String} (g : t = "open" ∨ t = "closed") {l : List Term}
    (hl : ∀ e ∈ l, E e) (key : KeyOk (.tuple #[.integer k, .atom t, Term.list l])) :
    TField E (.tuple #[.integer k, .atom t, Term.list l]) := by
  by_cases top : t = "open" ∧ l = []
  · obtain ⟨rfl, rfl⟩ := top
    exact Or.inl ⟨k, rfl⟩
  · refine Or.inr (Bdd.leaf_iff.mpr ⟨⟨⟨k, t, l, rfl, g, hl⟩, fun ⟨k', e⟩ => top ?_⟩, key⟩)
    obtain ⟨-, e₂, e₃⟩ := tuple3_inj e
    simp only [Term.atom.injEq] at e₂
    exact ⟨e₂, list_inj e₃⟩


/-! The operations keep `ExpC`: they only need the shape of fields. -/

section
variable {E : Term → Prop} (et : E (.atom "term"))
  (shape : ∀ {a}, E a → a = .atom "term" ∨ (∃ X, a = .map X) ∨ IsNode a)
include et shape

theorem expOps : KindsOps 1 (TField E) (LF E) MFTop (ValT E (fun (_ : Term) (_ : Unit) => True))
    (ValLN E (fun (_ : Term) (_ : Unit) => True) (fun _ => False))
    (ValMN (fun _ => False) (fun (_ : Term) (_ : Unit) => True)) :=
  ⟨tupleOps 1 ⟨et, fun _ => trivial, fun _ _ _ _ _ _ _ => trivial⟩,
    listOps 1 { term := et, den_term := fun _ => trivial, resp := fun _ _ _ _ _ _ _ => trivial, shape := shape }
      ⟨⟨[()], ()⟩, by simp, fun h => h⟩,
    mapOps 1⟩

theorem expC_union {a b c : Term} (ha : ExpC E a) (hb : ExpC E b)
    (run : Elixir.Module.Types.Descr.«bare_union/2» (D 3) a b = .ok c) : ExpC E c := by
  rcases ha with rfl | ⟨A, rfl, sA⟩
  · have : Elixir.Module.Types.Descr.«bare_union/2» (D 3) (.atom "term") b = .ok (.atom "term") := by
      unfold Elixir.Module.Types.Descr.«bare_union/2»; rfl
    rw [this] at run; cases run; exact Or.inl rfl
  rcases hb with rfl | ⟨B, rfl, sB⟩
  · rw [union_any_term] at run; cases run; exact Or.inl rfl
  obtain ⟨U, runU, sU, -, -⟩ := descr_union (FV := fun _ _ => True) (expOps et shape) (funTop_class (E := E)).ops
    (m := 2) (by omega) sA sB
  rw [show (3 : Nat) = 2 + 1 from rfl, runU] at run; cases run
  exact Or.inr ⟨U, rfl, sU⟩

theorem expC_inter {a b c : Term} (ha : ExpC E a) (hb : ExpC E b)
    (run : Elixir.Module.Types.Descr.«bare_intersection/2» (D 3) a b = .ok c) : ExpC E c := by
  rcases ha with rfl | ⟨A, rfl, sA⟩
  · have : Elixir.Module.Types.Descr.«bare_intersection/2» (D 3) (.atom "term") b = .ok b := by
      unfold Elixir.Module.Types.Descr.«bare_intersection/2»; rfl
    rw [this] at run; cases run; exact hb
  rcases hb with rfl | ⟨B, rfl, sB⟩
  · rw [inter_term_right] at run; cases run; exact Or.inr ⟨A, rfl, sA⟩
  obtain ⟨I, runI, sI, -, -⟩ := descr_inter (FV := fun _ _ => True) (expOps et shape) (funTop_class (E := E)).ops
    (m := 2) (by omega) sA sB
  rw [show (3 : Nat) = 2 + 1 from rfl, runI] at run; cases run
  exact Or.inr ⟨I, rfl, sI⟩

theorem expC_diff {a b c : Term} (ha : ExpC E a) (hb : ExpC E b)
    (run : Elixir.Module.Types.Descr.«bare_difference/2» (D 5) a b = .ok c) : ExpC E c := by
  rcases hb with rfl | ⟨B, rfl, sB⟩
  · rw [diff_term_right] at run; cases run
    exact Or.inr ⟨[], rfl, ⟨fun q h => by simp [mapLookup] at h, fun name w h => by simp [mapLookup] at h⟩⟩
  by_cases nB : B = []
  · subst nB; rw [diff_none_r] at run; cases run; exact ha
  have diffC : ∀ {A}, DescrC FunTop (TField E) (LF E) MFTop A →
      Elixir.Module.Types.Descr.«bare_difference/2» (D 5) (.map A) (.map B) = .ok c → ExpC E c := by
    intro A sA run
    obtain ⟨O, runO, sO, -, -⟩ := descr_diff (FV := fun _ _ => True) (expOps et shape) (funTop_class (E := E)).ops
      (m := 3) (by omega) sA sB
    rw [show (5 : Nat) = 3 + 2 from rfl, runO] at run; cases run
    exact Or.inr ⟨O, rfl, sO⟩
  rcases ha with rfl | ⟨A, rfl, sA⟩
  · obtain ⟨T, term, -⟩ := unfolded_term_fields
    obtain ⟨T', term', sT, -⟩ := termC (FV := fun _ _ => True) (expOps et shape) (Fn := FunTop) (funTop_class (E := E)).top
    rw [term] at term'; cases term'
    rw [diff_term_dyn _ term nB sB.static, ← diff_maps_dyn _ sT.static sB.static nB] at run
    exact diffC sT run
  · exact diffC sA run

end


/-! Equations without function constructors evaluate to `ExpC` types over their basic types and nodes. -/

section
variable {k : Int} {S : List (Term × Term)} {A : List Term}

theorem rel_shape {a : Term} (h : REl k S A a) : a = .atom "term" ∨ (∃ X, a = .map X) ∨ IsNode a := by
  rcases h with (rfl | ⟨X, rfl, -⟩) | ⟨b, -, -, -, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨X, rfl⟩)
  · exact Or.inr (Or.inr ⟨k, b, S, rfl⟩)

theorem expC_union_rel {a b c : Term} (ha : ExpC (REl k S A) a) (hb : ExpC (REl k S A) b)
    (run : Elixir.Module.Types.Descr.«bare_union/2» (D 3) a b = .ok c) : ExpC (REl k S A) c :=
  expC_union (el_term k S) rel_shape ha hb run

theorem expC_inter_rel {a b c : Term} (ha : ExpC (REl k S A) a) (hb : ExpC (REl k S A) b)
    (run : Elixir.Module.Types.Descr.«bare_intersection/2» (D 3) a b = .ok c) : ExpC (REl k S A) c :=
  expC_inter (el_term k S) rel_shape ha hb run

theorem expC_diff_rel {a b c : Term} (ha : ExpC (REl k S A) a) (hb : ExpC (REl k S A) b)
    (run : Elixir.Module.Types.Descr.«bare_difference/2» (D 5) a b = .ok c) : ExpC (REl k S A) c :=
  expC_diff (el_term k S) rel_shape ha hb run

theorem elemTerm_expC {x : Term} (h : ElemTerm x) : ExpC (REl k S A) x := by
  rcases h with rfl | ⟨X, rfl, v⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨X, rfl, valid_descrC v⟩

end

/-- Equations without function constructors evaluate to nested types that are `ExpC` types, when their variables
outside constructors have a lower rank than `r`. -/
theorem rec_eval_expC (k : Int) (S : List (Term × Term))
    (env : ∀ n v, mapLookup S n = some v → Syn (VarOf S) A False Bool.false v) (rank : Term → Nat)
    (hc : Contractive S rank) (r : Nat) :
    ∀ {arg : Bool} {x : Term}, Syn (VarOf S) A False arg x → (∀ m, Ung x m → rank m < r) →
      ∃ res, NestC (REl k S A) res ∧ ExpC (REl k S A) res ∧ ∀ m, 3 ≤ m →
        Elixir.Module.Types.Descr.«rec_eval/3» (D m) x (.integer k) (.map S) = .ok res := by
  induction r using Nat.strongRecOn with
  | ind r IH =>
  intro arg x h
  induction h with
  | leaf _ e => intro _; exact ⟨_, elemTerm_nest e, elemTerm_expC e, fun m _ => rec_eval_leaf e _ _ _⟩
  | @var n _ hn =>
    intro bound
    obtain ⟨v, look⟩ := Option.isSome_iff_exists.mp hn
    obtain ⟨res, nres, cres, run⟩ := IH (rank n) (bound n (Ung.var n)) (env n v look) fun m hm => hc n v m look hm
    exact ⟨res, nres, cres, fun m hm => by rw [rec_eval_var, map_get_lookup look]; exact run m hm⟩
  | or _ hl hr ihl ihr =>
    intro bound
    obtain ⟨a, na, ca, ra⟩ := ihl fun m h => bound m (Ung.orl h)
    obtain ⟨b, nb, cb, rb⟩ := ihr fun m h => bound m (Ung.orr h)
    obtain ⟨c, nc, rc⟩ := union_nest na nb
    exact ⟨c, nc, expC_union_rel ca cb (rc 3 (by omega)),
      fun m hm => by rw [rec_eval_or, ra m hm, rb m hm]; exact rc m (by omega)⟩
  | and _ hl hr ihl ihr =>
    intro bound
    obtain ⟨a, na, ca, ra⟩ := ihl fun m h => bound m (Ung.andl h)
    obtain ⟨b, nb, cb, rb⟩ := ihr fun m h => bound m (Ung.andr h)
    obtain ⟨c, nc, rc⟩ := inter_nest na nb
    exact ⟨c, nc, expC_inter_rel ca cb (rc 3 (by omega)),
      fun m hm => by rw [rec_eval_and, ra m hm, rb m hm]; exact rc m (by omega)⟩
  | diff _ hl hr ihl ihr =>
    intro bound
    obtain ⟨a, na, ca, ra⟩ := ihl fun m h => bound m (Ung.diffl h)
    obtain ⟨b, nb, cb, rb⟩ := ihr fun m h => bound m (Ung.diffr h)
    obtain ⟨c, nc, rc⟩ := diff_nest na nb
    exact ⟨c, nc, expC_diff_rel ca cb (rc 5 (by omega)),
      fun m hm => by rw [rec_eval_diff, ra m hm, rb m hm]; exact rc m hm⟩
  | not _ hx ih =>
    intro bound
    obtain ⟨a, na, ca, ra⟩ := ih fun m h => bound m (Ung.not h)
    obtain ⟨c, nc, rc⟩ := diff_nest (Or.inl rfl) na
    exact ⟨c, nc, expC_diff_rel (Or.inl rfl) ca (rc 5 (by omega)),
      fun m hm => by rw [rec_eval_not, ra m hm]; exact rc m hm⟩
  | list _ mx hx _ =>
    intro _
    obtain ⟨rr, el⟩ := rn_run (k := k) hx mx
    obtain ⟨k', run⟩ := list_descr_run _ _ el.static emptyList_tail (ElemTerm.static emptyList_elem) Bool.true
    refine ⟨_, Or.inr ⟨_, rfl, nest_list_bitmap (nfield_list (k := k') el (Or.inl emptyList_elem))⟩,
      Or.inr ⟨_, rfl, descrC_two (by decide) (by decide) (fieldC_llit el (Or.inl emptyList_elem))
        (Or.inl ⟨rfl, 4, rfl, by decide, by decide⟩)⟩, fun m hm => ?_⟩
    rw [rec_eval_list, rr]
    simpa [Elixir.Module.Types.Descr.«list/1», boolAtom] using run m
  | nel _ mx hx _ =>
    intro _
    obtain ⟨rr, el⟩ := rn_run (k := k) hx mx
    obtain ⟨k', run⟩ := list_descr_run _ _ el.static emptyList_tail (ElemTerm.static emptyList_elem) Bool.false
    refine ⟨_, Or.inr ⟨_, rfl, nest_one (by simp) (nfield_list (k := k') el (Or.inl emptyList_elem))⟩,
      Or.inr ⟨_, rfl, descrC_one (by decide) (fieldC_llit el (Or.inl emptyList_elem))⟩, fun m hm => ?_⟩
    rw [rec_eval_nel, rr]
    simpa [Elixir.Module.Types.Descr.«non_empty_list/1», Elixir.Module.Types.Descr.«non_empty_list/2», boolAtom]
      using run m
  | nelt _ mx my hx hy _ _ =>
    intro _
    obtain ⟨rr, el⟩ := rn_run (k := k) hx mx
    obtain ⟨rt, et⟩ := rn_run (k := k) hy my
    rcases el_tail et with top | tail
    · refine ⟨_, Or.inr ⟨_, rfl, nest_one (by simp) (nfield_list (k := 46675407) (el_term k S) (el_term k S))⟩,
        Or.inr ⟨_, rfl, descrC_one (by decide) (fieldC_llit (el_term k S) (el_term k S))⟩, fun m hm => ?_⟩
      rw [rec_eval_nelt, rr, rt]
      simp only [Lynx.Except.ok_bind, top, Elixir.Module.Types.Descr.«non_empty_list/2»]
      exact list_descr_term m _ el.static
    · obtain ⟨k', run⟩ := list_descr_run _ _ el.static tail et.static Bool.false
      refine ⟨_, Or.inr ⟨_, rfl, nest_one (by simp) (nfield_list (k := k') el et)⟩,
        Or.inr ⟨_, rfl, descrC_one (by decide) (fieldC_llit el et)⟩, fun m hm => ?_⟩
      rw [rec_eval_nelt, rr, rt]
      simpa [Elixir.Module.Types.Descr.«non_empty_list/2», boolAtom] using run m
  | tuple _ ml hl _ =>
    intro _
    have mp := rn_map (k := k) (S := S) "-rec_eval/3-fun-0-" (fun x => by rw [Erlang.program.«Elixir.Module.Types.Descr:-rec_eval/3-fun-0-/1».pure]; rfl) (fun m x => by rw [Erlang.program.«Elixir.Module.Types.Descr:-rec_eval/3-fun-0-/1».pure, Erlang.program.«Elixir.Module.Types.Descr:-rec_eval/3-fun-0-/1».pure]) ml hl
    obtain ⟨k', run, key⟩ := rtuple_run "closed" (Or.inr rfl) _ fun e me => ((mp 0).2 e me).static
    refine ⟨_, nest_tuple_map (k' := k') (Or.inr rfl) (mp 0).2,
      Or.inr ⟨_, rfl, descrC_one (by decide) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, tfield_lit (Or.inr rfl) (mp 0).2 key⟩)))))⟩, fun m hm => ?_⟩
    rw [rec_eval_tuple, (mp m).1]
    simpa [Elixir.Module.Types.Descr.«tuple/1»] using run
  | otuple _ ml hl _ =>
    intro _
    have mp := rn_map (k := k) (S := S) "-rec_eval/3-fun-1-" (fun x => by rw [Erlang.program.«Elixir.Module.Types.Descr:-rec_eval/3-fun-1-/1».pure]; rfl) (fun m x => by rw [Erlang.program.«Elixir.Module.Types.Descr:-rec_eval/3-fun-1-/1».pure, Erlang.program.«Elixir.Module.Types.Descr:-rec_eval/3-fun-1-/1».pure]) ml hl
    obtain ⟨k', run, key⟩ := rtuple_run "open" (Or.inl rfl) _ fun e me => ((mp 0).2 e me).static
    refine ⟨_, nest_tuple_map (k' := k') (Or.inl rfl) (mp 0).2,
      Or.inr ⟨_, rfl, descrC_one (by decide) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, tfield_lit (Or.inl rfl) (mp 0).2 key⟩)))))⟩, fun m hm => ?_⟩
    rw [rec_eval_otuple, (mp m).1]
    simpa [Elixir.Module.Types.Descr.«open_tuple/1», Elixir.Module.Types.Descr.«open_tuple/2»] using run
  | fn _ f _ _ _ _ _ _ => exact f.elim

/-- Nodes of arguments of contractive equations without function constructors expand to `ExpC` types. -/
theorem rexpand_node_expC {k : Int} {S : List (Term × Term)} {A : List Term} (env : EnvOk False S A) {a : Term}
    {arg : Bool} (ha : Syn (VarOf S) A False arg a) :
    ∃ r, ExpC (REl k S A) r ∧ ∀ m, 3 ≤ m →
      Elixir.Module.Types.Descr.«expand_node/1» (D m) (.tuple #[.integer k, a, .map S]) = .ok r := by
  have unf : ∀ m, Elixir.Module.Types.Descr.«expand_node/1» (D m) (.tuple #[.integer k, a, .map S]) =
      Elixir.Module.Types.Descr.«rec_eval/3» (D m) a (.integer k) (.map S) := by
    intro m
    unfold Elixir.Module.Types.Descr.«expand_node/1»
    simp [Erlang.erlang.«is_integer/1», Erlang.erlang.«is_map/1», Lynx.Except.andAlso]
  obtain ⟨eqs, -, rank, R, hc, hR⟩ := env
  obtain ⟨r, -, cr, run⟩ := rec_eval_expC k S eqs rank hc R ha fun m h => hR m (ung_var h ha)
  exact ⟨r, cr, fun m hm => by rw [unf]; exact run m hm⟩


/-! From `ExpC` types over the arguments to semantic types of the group. -/

section
variable {E E' : Term → Prop} (h : ∀ e, E e → E' e)
include h

theorem DomsV.mono {dl : List (Term × Term)} (hd : DomsV E dl) : DomsV E' dl :=
  ⟨fun e me => ⟨(hd.1 e me).1, h _ (hd.1 e me).2⟩, hd.2⟩

theorem TagV.mono {tag : Term} (ht : TagV E tag) : TagV E' tag := by
  rcases ht with e | e | ⟨dl, e, hd⟩
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr ⟨dl, e, DomsV.mono h hd⟩)

theorem FieldsV.mono {l : List (Term × Term)} (hl : FieldsV E l) : FieldsV E' l :=
  ⟨fun e me => ⟨(hl.1 e me).1, fieldValue_mono h (hl.1 e me).2⟩, hl.2⟩

theorem MapLitV.mono {t : Term} (ht : MapLitV E t) : MapLitV E' t :=
  let ⟨k, tag, l, e, tv, fv⟩ := ht; ⟨k, tag, l, e, TagV.mono h tv, FieldsV.mono h fv⟩

end

theorem nfield_list_bdd {E : Term → Prop} {w : Term} (h : NField E "list" w) : Bdd (LLit E) w := by
  rcases h with ⟨-, -, n, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, b⟩
  · exact absurd rfl n
  all_goals first | exact b | simp at e

theorem nfield_tuple_of {E : Term → Prop} {w : Term} (h : NField E "tuple" w) : OField (TupleOk E) w := by
  rcases h with ⟨n, -⟩ | ⟨e, -⟩ | ⟨-, f⟩ | ⟨e, -⟩ | ⟨e, -⟩
  · exact absurd rfl n
  all_goals first | exact f | simp at e

/-- `ExpC` maps whose literal elements are also nested over `E'` are semantic maps over `E'`. -/
theorem descrC_of_expC {E E' : Term → Prop} {R : List (Term × Term)} (sR : DescrC FunTop (TField E) (LF E) MFTop R)
    (nR : NestFields E' R) : DescrC FunTop (TField E') (LF E') (MField E') R := by
  refine ⟨sR.keys, fun name w hw => ?_⟩
  rcases sR.fields name w hw with ⟨rfl, b⟩ | ⟨rfl, a⟩ | ⟨rfl, f⟩ | ⟨rfl, -⟩ | ⟨rfl, t⟩ | ⟨rfl, m⟩
  · exact Or.inl ⟨rfl, b⟩
  · exact Or.inr (Or.inl ⟨rfl, a⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, f⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, nfield_list_bdd (nR.fields _ _ hw)⟩)))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))))
    rcases t with top | bt
    · exact Or.inl top
    rcases nfield_tuple_of (nR.fields _ _ hw) with top | bt'
    · exact Or.inl top
    · exact Or.inr ((Bdd.and bt' bt).mono fun _ ⟨o, l⟩ => ⟨o, l.2⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,
      OField.mono (fun _ ⟨v, nt, key⟩ => ⟨MapLitV.mono (fun _ f => f.elim) v, nt, key⟩) m⟩))))


/-! The nodes of a group satisfy what its semantics needs. -/

/-- The arguments of a group that compare equal are equal: true of canonical arguments without floats. -/
def ArgsDistinct (A : List Term) (n : Term) : Prop :=
  ∀ a ∈ groupArgs A n, ∀ a' ∈ groupArgs A n, Term.compare (Term.fuel a a') a a' = .eq → a = a'

open Classical in
/-- What a node expands to at every call depth from 3. -/
noncomputable def nodeExp (nd : Term) : Term :=
  if h : ∃ r, ∀ m, 3 ≤ m → Elixir.Module.Types.Descr.«expand_node/1» (D m) nd = .ok r then Classical.choose h
  else .nil

theorem nodeExp_spec {nd r : Term} (h : ∀ m, 3 ≤ m → Elixir.Module.Types.Descr.«expand_node/1» (D m) nd = .ok r) :
    nodeExp nd = r := by
  have ex : ∃ r, ∀ m, 3 ≤ m → Elixir.Module.Types.Descr.«expand_node/1» (D m) nd = .ok r := ⟨r, h⟩
  simp only [nodeExp, ex, ↓reduceDIte]
  have e := (Classical.choose_spec ex 3 (Nat.le_refl _)).symm.trans (h 3 (Nat.le_refl _))
  cases e; rfl

/-- Contractive equations without function constructors, whose arguments compare equal only when equal, give a
group whose nodes satisfy what its semantics needs. -/
theorem group_nodesOk {k : Int} {S : List (Term × Term)} {A : List Term} (env : EnvOk False S A) {n : Term}
    (hn : VarOf S n) (dis : ArgsDistinct A n) :
    ∃ L N, GroupOk (groupNodes k S A n) L N 3 ∧ NodesOk FunTop (groupNodes k S A n) L N nodeExp := by
  obtain ⟨L, N, g⟩ := group_ok (k := k) env hn
  have syn : ∀ a ∈ groupArgs A n, Syn (VarOf S) A False Bool.true a := by
    intro a ma
    rcases List.mem_cons.mp ma with rfl | ma
    · exact .var _ hn
    · exact env.2.1 a (List.mem_filter.mp ma).1
  refine ⟨L, N, g, ⟨funTop_class, fun nd mnd => ?_, fun nd mnd nd' mnd' c => ?_, fun nd mnd => ?_,
    fun nd mnd m hm => ?_⟩⟩
  · obtain ⟨a, -, rfl⟩ := List.mem_map.mp mnd
    exact ⟨k, a, S, rfl⟩
  · obtain ⟨a, ma, rfl⟩ := List.mem_map.mp mnd
    obtain ⟨a', ma', rfl⟩ := List.mem_map.mp mnd'
    obtain ⟨b₀, b₁, b₂, e, -, c₁, -⟩ := tuple3_cmp c
    obtain ⟨-, rfl, -⟩ := tuple3_inj e
    rw [dis a ma a' ma' c₁]
  · obtain ⟨-, -, -, r, run, hr, nr⟩ := g.nodes nd mnd
    rw [nodeExp_spec run]
    obtain ⟨a, ma, rfl⟩ := List.mem_map.mp mnd
    obtain ⟨r', cr, run'⟩ := rexpand_node_expC (k := k) env (syn a ma)
    have e := (run 3 (Nat.le_refl _)).symm.trans (run' 3 (Nat.le_refl _))
    cases e
    refine ⟨⟨hr, ?_⟩, fun mr => ?_⟩
    · rcases cr with rfl | ⟨R, rfl, sR⟩
      · exact Or.inl rfl
      · rcases nr with h | ⟨R', h, nR⟩
        · cases h
        · cases h
          exact Or.inr (Or.inr ⟨R, rfl, descrC_of_expC sR nR⟩)
    · obtain ⟨b, -, e⟩ := List.mem_map.mp mr
      rcases cr with h | ⟨R, h, -⟩ <;> rw [h] at e <;> cases e
  · obtain ⟨-, -, -, r, run, -, -⟩ := g.nodes nd mnd
    rw [nodeExp_spec run]
    exact run m hm

/-- Contractive equations without function constructors, whose arguments compare equal only when equal: from some
call depth, at the empty seen set, emptiness, subtyping and disjointness checks on the types over the group (the root
node among them) decide what values they hold. -/
theorem equations_exact {k : Int} {S : List (Term × Term)} {A : List Term} (env : EnvOk False S A) {n : Term}
    (hn : VarOf S n) (dis : ArgsDistinct A n) :
    ∃ L N K, ELd FunTop (groupNodes k S A n) L N (.tuple #[.integer k, .tuple #[.atom "var", n], .map S]) ∧
      ElemSemS (ELd FunTop (groupNodes k S A n) L N) K GW
        (gdw (E0 (groupNodes k S A n) L N) (groupNodes k S A n) nodeExp) (· = []) ∧
      ElemDisjSem (ELd FunTop (groupNodes k S A n) L N) K GW
        (gdw (E0 (groupNodes k S A n) L N) (groupNodes k S A n) nodeExp) (· = []) := by
  obtain ⟨L, N, g, no⟩ := group_nodesOk (k := k) env hn dis
  obtain ⟨K', hK, ops, dops, jops⟩ := eld_ops g no
  exact ⟨L, N, K' + 12, ⟨(g.nodes _ root_mem).2.2.1, Or.inr (Or.inl root_mem)⟩,
    group_exact_nil g no hK ops dops jops⟩

end Elixir.STTDescrProofsTest.Nest
