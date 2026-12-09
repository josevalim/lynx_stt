module

public import Erlang.program
public import RecursiveNode

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Recursive types of any equations: the syntax `Descr.recursive/2` accepts, whose variables occur only inside
constructors, and the expansion of their nodes into types whose elements are basic types and nodes of the same
equations. -/

/-- Nodes of any recursive group: a key, a term, and the equations. -/
def GNode (e : Term) : Prop := ∃ (k : Int) (a : Term) (S : List (Term × Term)), e = .tuple #[.integer k, a, .map S]

/-- Static types: the top type, maps without a dynamic part, or nodes of any group. -/
def GStatic (e : Term) : Prop :=
  e = .atom "term" ∨ (∃ X, e = .map X ∧ mapLookup X (.atom "dynamic") = Option.none) ∨ GNode e

theorem split_gstatic {e : Term} (h : GStatic e) :
    Elixir.Module.Types.Descr.«split_dynamic/1» e = .ok (.tuple #[e, e, .atom "false"]) := by
  rcases h with rfl | ⟨X, rfl, sX⟩ | ⟨k, a, S, rfl⟩
  · rfl
  · unfold Elixir.Module.Types.Descr.«split_dynamic/1»
    simp [getMapKeys_single, sX]
  · rfl

theorem gdescr_fields (l : List Term) (hl : ∀ e ∈ l, GStatic e) :
    ∀ (acc dacc : List Term) (se : Bool), ∃ se' : Bool,
      Elixir.Module.Types.Descr.«tuple_descr_fields/5» (Term.list l) (Term.list acc) (Term.list dacc)
        (.atom "false") (boolAtom se) =
      .ok (Term.tuple #[Term.list (l.reverse ++ acc), Term.list (l.reverse ++ dacc), Term.atom "false", boolAtom se']) := by
  induction l with
  | nil => intro acc dacc se; exact ⟨se, by simp [Elixir.Module.Types.Descr.«tuple_descr_fields/5»]⟩
  | cons x xs ih =>
    intro acc dacc se
    have hx := hl x List.mem_cons_self
    obtain ⟨se', run⟩ := ih (fun e m => hl e (List.mem_cons_of_mem _ m)) (x :: acc) (x :: dacc)
      (se || (Term.compare (Term.fuel x (.map [])) x (.map []) == .eq))
    refine ⟨se', ?_⟩
    have eq : Erlang.erlang.«==/2» x (.map []) = .ok (boolAtom (Term.compare (Term.fuel x (.map [])) x (.map []) == .eq)) := by
      simp only [Erlang.erlang.«==/2», equal_eq_decide]; by_cases h : Term.compare (Term.fuel x (.map [])) x (.map []) = .eq <;> simp [h, boolAtom]
    rw [Elixir.Module.Types.Descr.«tuple_descr_fields/5».eq_def]
    simp only [Term.list] at run ⊢
    cases se <;> cases hd : (Term.compare (Term.fuel x (.map [])) x (.map []) == .eq) <;>
      simp_all [split_gstatic hx, Lynx.Except.orElse, boolAtom]

/-- Tuples of static elements build a single literal of those elements. -/
theorem rtuple_run (t : String) (g : t = "open" ∨ t = "closed") (l : List Term) (hl : ∀ e ∈ l, GStatic e) :
    ∃ k : Int, Elixir.Module.Types.Descr.«tuple_descr/2» (.atom t) (Term.list l) =
      .ok (.map [(.atom "tuple", .tuple #[.integer k, .atom t, Term.list l])]) ∧
      KeyOk (.tuple #[.integer k, .atom t, Term.list l]) := by
  obtain ⟨k, leaf, key⟩ := leaf_new_key t g l
  obtain ⟨se, fields⟩ := gdescr_fields l hl [] [] Bool.false
  refine ⟨k, ?_, key⟩
  have rev : Erlang.lists.«reverse/1» (Term.list l.reverse) = .ok (Term.list l) := by
    simpa using reverse1_list l.reverse
  replace fields : Elixir.Module.Types.Descr.«tuple_descr_fields/5» (Term.list l) .nil .nil (.atom "false")
      (.atom "false") = .ok (Term.tuple #[Term.list l.reverse, Term.list l.reverse, .atom "false", boolAtom se]) := by
    simpa [Term.list, boolAtom] using fields
  simp [Elixir.Module.Types.Descr.«tuple_descr/2», fields, Elixir.Module.Types.Descr.«tuple_descr_static/2»,
    Elixir.Module.Types.Descr.«tuple_new/2», rev, leaf]

/-- Leaves of BDDs whose second component is not a list are keyed by their hash. -/
theorem leaf_any (x y : Term) (hx : x ≠ .atom "closed") (hy : Erlang.erlang.«is_list/1» y = .ok (.atom "false")) :
    ∃ k : Int, Elixir.Module.Types.Descr.«bdd_leaf_new/2» x y = .ok (.tuple #[.integer k, x, y]) := by
  obtain ⟨hash, hrun, -⟩ := Erlang.erlang.phash2_range (.cons x y)
  refine ⟨hash, ?_⟩
  have key : Elixir.Module.Types.Descr.«bdd_leaf_key/2» y (.integer hash) = .ok (.integer hash) := by
    unfold Elixir.Module.Types.Descr.«bdd_leaf_key/2»
    simp [hy]
  unfold Elixir.Module.Types.Descr.«bdd_leaf_new/2»
  split
  · exact absurd rfl hx
  · simp [hrun, key]

/-- Tails of list literals: nodes, or maps without lists. -/
def TailT (t : Term) : Prop := GNode t ∨ ∃ X, t = .map X ∧ mapLookup X (.atom "list") = Option.none

theorem TailT.not_list {t : Term} (h : TailT t) : Erlang.erlang.«is_list/1» t = .ok (.atom "false") := by
  rcases h with ⟨k, a, S, rfl⟩ | ⟨X, rfl, -⟩ <;> rfl

theorem list_static_run (h t : Term) (hh : h ≠ .atom "closed") (ht : TailT t) (e : Bool) :
    ∃ k : Int, ∀ m, Elixir.Module.Types.Descr.«list_descr_static/3» (D m) h t (boolAtom e) =
      .ok (if e then .map [(.atom "list", .tuple #[.integer k, h, t]), (.atom "bitmap", .integer 4)]
        else .map [(.atom "list", .tuple #[.integer k, h, t])]) := by
  obtain ⟨k, leaf⟩ := leaf_any h t hh ht.not_list
  refine ⟨k, fun m => ?_⟩
  have new : Elixir.Module.Types.Descr.«list_new/2» h t = .ok (.tuple #[.integer k, h, t]) := leaf
  rcases ht with ⟨k', a, S, rfl⟩ | ⟨X, rfl, nl⟩
  · cases e <;> simp [Elixir.Module.Types.Descr.«list_descr_static/3», new, boolAtom, Term.isMember]
  · have take : Erlang.maps.«take/2» (.atom "list") (.map X) = .ok (.atom "error") := by
      simp [Erlang.maps.«take/2», nl]
    cases e <;> simp [Elixir.Module.Types.Descr.«list_descr_static/3», new, take, boolAtom, Term.isMember]

theorem eqeq_bool (x y : Term) : ∃ b : Bool, Erlang.erlang.«==/2» x y = .ok (boolAtom b) := by
  refine ⟨Term.compare (Term.fuel x y) x y == .eq, ?_⟩
  simp only [Erlang.erlang.«==/2», equal_eq_decide]
  by_cases h : Term.compare (Term.fuel x y) x y = .eq <;> simp [h, boolAtom]

theorem GStatic.not_list {t : Term} (h : GStatic t) : Erlang.erlang.«is_list/1» t = .ok (.atom "false") := by
  rcases h with rfl | ⟨X, rfl, -⟩ | ⟨k, a, S, rfl⟩ <;> rfl

theorem GStatic.ne_closed {t : Term} (h : GStatic t) : t ≠ .atom "closed" := by
  rcases h with rfl | ⟨X, rfl, -⟩ | ⟨k, a, S, rfl⟩ <;> simp

theorem TailT.static {t : Term} (h : TailT t) (st : ∀ X, t = .map X → mapLookup X (.atom "dynamic") = Option.none) :
    GStatic t := by
  rcases h with hn | ⟨X, rfl, -⟩
  · exact Or.inr (Or.inr hn)
  · exact Or.inr (Or.inl ⟨X, rfl, st X rfl⟩)

/-- Lists of static element types and tails. -/
theorem list_descr_run (h t : Term) (hh : GStatic h) (ht : TailT t) (st : GStatic t) (e : Bool) :
    ∃ k : Int, ∀ m, Elixir.Module.Types.Descr.«list_descr/3» (D m) h t (boolAtom e) =
      .ok (if e then .map [(.atom "list", .tuple #[.integer k, h, t]), (.atom "bitmap", .integer 4)]
        else .map [(.atom "list", .tuple #[.integer k, h, t])]) := by
  obtain ⟨k, run⟩ := list_static_run h t hh.ne_closed ht e
  refine ⟨k, fun m => ?_⟩
  have run := run m
  obtain ⟨b₁, e₁⟩ := eqeq_bool h (.map [])
  obtain ⟨b₂, e₂⟩ := eqeq_bool t (.map [])
  unfold Elixir.Module.Types.Descr.«list_descr/3»
  simp only [boolAtom] at run
  cases b₁ <;> cases b₂ <;> simp [boolAtom] at e₁ e₂ <;>
    simp [split_gstatic hh, split_gstatic st, run, Lynx.Except.orElse, e₁, e₂, boolAtom]

/-- Non-empty lists with the top tail are the top non-empty list. -/
theorem list_descr_term (m : Nat) (h : Term) (hh : GStatic h) :
    Elixir.Module.Types.Descr.«list_descr/3» (D m) h (.atom "term") (.atom "false") =
      .ok (.map [(.atom "list", .tuple #[.integer 46675407, .atom "term", .atom "term"])]) := by
  obtain ⟨b₁, e₁⟩ := eqeq_bool h (.map [])
  obtain ⟨b₂, e₂⟩ := eqeq_bool (.atom "term") (.map [])
  unfold Elixir.Module.Types.Descr.«list_descr/3»
  cases b₁ <;> cases b₂ <;> simp [boolAtom] at e₁ e₂ <;>
    simp [split_gstatic hh, split_gstatic (Or.inl rfl : GStatic (.atom "term")), Lynx.Except.orElse,
      Elixir.Module.Types.Descr.«list_descr_static/3», Term.isMember, e₁, e₂]

/-- Functions of static arguments and returns build a single arrow. -/
theorem fun_run (args : List Term) (hargs : ∀ a ∈ args, GStatic a) (ret : Term) (hret : GStatic ret) :
    ∃ k : Int, ∀ m, 1 ≤ m → Elixir.Module.Types.Descr.«fun/2» (D m) (Term.list args) ret =
      .ok (.map [(.atom "fun", .tuple #[.atom "union", .map [(.integer args.length, .tuple #[.integer k, Term.list args, ret])]])]) := by
  obtain ⟨k, leaf⟩ := leaf_any (Term.list args) ret (by cases args <;> simp [Term.list]) hret.not_list
  obtain ⟨r, ⟨s, d, rfl⟩, run⟩ := foldl_uni 1 "Elixir.Module.Types.Descr" "-fun_descr/2-fun-0-" #[]
    (fun a => ∃ s d, a = .tuple #[s, d, .atom "false"]) args (by
      intro x mx a ⟨s, d, ha⟩
      subst ha
      refine ⟨.tuple #[.cons x s, .cons x d, .atom "false"], ⟨_, _, rfl⟩, fun m hm => ?_⟩
      obtain ⟨m', rfl, -⟩ := succ_of_le hm
      rw [Erlang.program.«Elixir.Module.Types.Descr:-fun_descr/2-fun-0-/2».pure]
      simp [Elixir.Module.Types.Descr.«-fun_descr/2-fun-0-/2», split_gstatic (hargs x mx),
        Lynx.Except.orElse]) (.tuple #[.nil, .nil, .atom "false"]) ⟨_, _, rfl⟩
  refine ⟨k, fun m hm => ?_⟩
  have hl : Erlang.erlang.«is_list/1» (Term.list args) = .ok (.atom "true") := by
    cases args <;> simp [Erlang.erlang.«is_list/1»]
  unfold Elixir.Module.Types.Descr.«fun/2» Elixir.Module.Types.Descr.«fun_descr/2»
  simp [hl, length_list, run m hm, split_gstatic hret, Lynx.Except.orElse, isMember,
    Elixir.Module.Types.Descr.«fun_new/3», leaf]

/-! The syntax of equations. -/

/-- Equations over the variables `Nm` whose constructor arguments lie in `A`: basic types, variables, combinations of equations, and constructors of
arguments. The flag tells arguments of constructors (`Bool.true`) from equations; both are the same syntax. -/
inductive Syn (Nm : Term → Prop) (A : List Term) (F : Prop) : Bool → Term → Prop
  | leaf {x : Term} (arg : Bool) : ElemTerm x → Syn Nm A F arg x
  | var {n : Term} (arg : Bool) : Nm n → Syn Nm A F arg (.tuple #[.atom "var", n])
  | or {l r : Term} (arg : Bool) : Syn Nm A F Bool.false l → Syn Nm A F Bool.false r → Syn Nm A F arg (.tuple #[.atom "or", l, r])
  | and {l r : Term} (arg : Bool) : Syn Nm A F Bool.false l → Syn Nm A F Bool.false r → Syn Nm A F arg (.tuple #[.atom "and", l, r])
  | diff {l r : Term} (arg : Bool) : Syn Nm A F Bool.false l → Syn Nm A F Bool.false r →
      Syn Nm A F arg (.tuple #[.atom "diff", l, r])
  | not {x : Term} (arg : Bool) : Syn Nm A F Bool.false x → Syn Nm A F arg (.tuple #[.atom "not", x])
  | list {x : Term} (arg : Bool) : x ∈ A → Syn Nm A F Bool.true x → Syn Nm A F arg (.tuple #[.atom "list", x])
  | nel {x : Term} (arg : Bool) : x ∈ A → Syn Nm A F Bool.true x → Syn Nm A F arg (.tuple #[.atom "non_empty_list", x])
  | nelt {x y : Term} (arg : Bool) : x ∈ A → y ∈ A → Syn Nm A F Bool.true x → Syn Nm A F Bool.true y →
      Syn Nm A F arg (.tuple #[.atom "non_empty_list", x, y])
  | tuple {l : List Term} (arg : Bool) : (∀ a ∈ l, a ∈ A) → (∀ a ∈ l, Syn Nm A F Bool.true a) →
      Syn Nm A F arg (.tuple #[.atom "tuple", Term.list l])
  | otuple {l : List Term} (arg : Bool) : (∀ a ∈ l, a ∈ A) → (∀ a ∈ l, Syn Nm A F Bool.true a) →
      Syn Nm A F arg (.tuple #[.atom "open_tuple", Term.list l])
  | fn {l : List Term} {r : Term} (arg : Bool) : F → (∀ a ∈ l, a ∈ A) → (∀ a ∈ l, Syn Nm A F Bool.true a) → r ∈ A →
      Syn Nm A F Bool.true r → Syn Nm A F arg (.tuple #[.atom "fun", Term.list l, r])

/-- Syntax without a restriction on function constructors. -/
theorem Syn.any {Nm : Term → Prop} {A : List Term} {F : Prop} {arg : Bool} {x : Term} (h : Syn Nm A F arg x) :
    Syn Nm A True arg x := by
  induction h with
  | leaf arg e => exact .leaf arg e
  | var arg n => exact .var arg n
  | or arg _ _ il ir => exact .or arg il ir
  | and arg _ _ il ir => exact .and arg il ir
  | diff arg _ _ il ir => exact .diff arg il ir
  | not arg _ ih => exact .not arg ih
  | list arg mx _ ih => exact .list arg mx ih
  | nel arg mx _ ih => exact .nel arg mx ih
  | nelt arg mx my _ _ ix iy => exact .nelt arg mx my ix iy
  | tuple arg ml _ ih => exact .tuple arg ml ih
  | otuple arg ml _ ih => exact .otuple arg ml ih
  | fn arg _ ml _ mr _ ih ir => exact .fn arg trivial ml ih mr ir

/-- The variables of the equations `S`. -/
def VarOf (S : List (Term × Term)) (n : Term) : Prop := (mapLookup S n).isSome = Bool.true

/-- Element types of the expansions of the nodes of the equations `S` with key `k`: basic types and the nodes of
arguments that are not basic types. -/
def REl (k : Int) (S : List (Term × Term)) (A : List Term) (e : Term) : Prop :=
  ElemTerm e ∨ ∃ a, a ∈ A ∧ Syn (VarOf S) A True Bool.true a ∧ ¬ElemTerm a ∧ e = .tuple #[.integer k, a, .map S]

/-- Syntax that is not a basic type starts with an atom tag. -/
def SynHead (a : Term) : Prop := ∃ (tag : String) (rest : List Term), a = .tuple ⟨.atom tag :: rest⟩

theorem Syn.head {Nm : Term → Prop} {A : List Term} {F : Prop} {arg : Bool} {a : Term} (h : Syn Nm A F arg a) (nb : ¬ElemTerm a) : SynHead a := by
  cases h with
  | leaf _ e => exact absurd e nb
  | var _ _ | or _ _ _ | and _ _ _ | diff _ _ _ | not _ _ | list _ _ | nel _ _ | nelt _ _ _ | tuple _ _ | otuple _ _
  | fn _ _ _ _ => exact ⟨_, _, rfl⟩

theorem ElemTerm.static {e : Term} (h : ElemTerm e) : GStatic e := by
  rcases h with rfl | ⟨X, rfl, v⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨X, rfl, v.static⟩)

theorem REl.static {k : Int} {S : List (Term × Term)} {A : List Term} {e : Term} (h : REl k S A e) : GStatic e := by
  rcases h with h | ⟨a, -, -, -, rfl⟩
  · exact ElemTerm.static h
  · exact Or.inr (Or.inr ⟨k, a, S, rfl⟩)

theorem rec_node_leaf {a : Term} (h : ElemTerm a) (key env : Term) :
    Elixir.Module.Types.Descr.«rec_node/3» a key env = .ok a := by
  rcases h with rfl | ⟨X, rfl, -⟩
  · simp [Elixir.Module.Types.Descr.«rec_node/3», Erlang.erlang.«is_map/1», Erlang.erlang.«==/2», Lynx.Except.orElse]
  · simp [Elixir.Module.Types.Descr.«rec_node/3», Erlang.erlang.«is_map/1», Lynx.Except.orElse]

theorem rec_node_head {a : Term} (h : SynHead a) (key env : Term) :
    Elixir.Module.Types.Descr.«rec_node/3» a key env = .ok (.tuple #[key, a, env]) := by
  obtain ⟨tag, rest, rfl⟩ := h
  unfold Elixir.Module.Types.Descr.«rec_node/3»
  rcases rest with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩ <;>
    simp [Erlang.erlang.«is_map/1», Erlang.erlang.«==/2», Lynx.Except.orElse, Lynx.Except.andAlso,
      Erlang.erlang.«is_tuple/1», Erlang.erlang.«tuple_size/1», Erlang.erlang.«element/2», Erlang.erlang.«is_integer/1»,
      Lynx.Except.guard] <;>
    split <;> simp_all [Except.tryWith]

theorem rec_node_el {k : Int} {S : List (Term × Term)} {A : List Term} {F : Prop} {a : Term} (h : Syn (VarOf S) A F Bool.true a)
    (ma : a ∈ A) :
    ∃ r, Elixir.Module.Types.Descr.«rec_node/3» a (.integer k) (.map S) = .ok r ∧ REl k S A r := by
  by_cases b : ElemTerm a
  · exact ⟨a, rec_node_leaf b _ _, Or.inl b⟩
  · exact ⟨_, rec_node_head (h.head b) _ _, Or.inr ⟨a, ma, h.any, b, rfl⟩⟩

/-- Mapping a function over a list, one element at a time. -/
theorem map1_run (d : Dispatcher) (f : Term) (g : Term → Term) :
    ∀ l : List Term, (∀ x ∈ l, Dispatcher.pure d f #[x] = .ok (g x)) →
      Erlang.lists.«map_1/2» d f (Term.list l) = .ok (Term.list (l.map g)) := by
  intro l
  induction l with
  | nil => intro _; simp [Erlang.lists.«map_1/2», Term.list]
  | cons x xs ih =>
    intro h
    rw [Erlang.lists.«map_1/2».eq_def]
    simp [Term.list] at ih ⊢
    simp [h x List.mem_cons_self, ih (fun y my => h y (List.mem_cons_of_mem _ my))]

theorem map_run (d : Dispatcher) (f : Term) (g : Term → Term)
    (hfun : Erlang.erlang.«is_function/2» f (.integer 1) = .ok (.atom "true")) (l : List Term)
    (h : ∀ x ∈ l, Dispatcher.pure d f #[x] = .ok (g x)) :
    Erlang.lists.«map/2» d f (Term.list l) = .ok (Term.list (l.map g)) := by
  have rest := map1_run d f g l h
  cases l with
  | nil => simp [Erlang.lists.«map/2», hfun, Term.list]
  | cons x xs =>
    have tl := map1_run d f g xs (fun y my => h y (List.mem_cons_of_mem _ my))
    simp [Erlang.lists.«map/2», hfun, Term.list, h x List.mem_cons_self] at tl ⊢
    simp [tl]

/-! Constructors of element types build nested types over them. -/

theorem lookup_one {name : String} {w q v : Term} (h : mapLookup [(.atom name, w)] q = some v) :
    q = .atom name ∧ v = w := by
  simp only [mapLookup, List.find?_cons, List.find?_nil, equalExact_eq_decide] at h
  by_cases e : compareExact (fuel q (.atom name)) q (.atom name) = .eq
  · simp [e] at h; exact ⟨(compareExact_eq_atom _ _).mp e, h.symm⟩
  · simp [e] at h

theorem lookup_two {n₁ n₂ : String} {w₁ w₂ q v : Term} (h : mapLookup [(.atom n₁, w₁), (.atom n₂, w₂)] q = some v) :
    (q = .atom n₁ ∧ v = w₁) ∨ (q = .atom n₂ ∧ v = w₂) := by
  simp only [mapLookup, List.find?_cons, List.find?_nil, equalExact_eq_decide] at h
  by_cases e : compareExact (fuel q (.atom n₁)) q (.atom n₁) = .eq
  · simp [e] at h; exact Or.inl ⟨(compareExact_eq_atom _ _).mp e, h.symm⟩
  · by_cases e₂ : compareExact (fuel q (.atom n₂)) q (.atom n₂) = .eq
    · simp [e, e₂] at h; exact Or.inr ⟨(compareExact_eq_atom _ _).mp e₂, h.symm⟩
    · simp [e, e₂] at h

theorem nest_one {E : Term → Prop} {name : String} {w : Term}
    (hn : name = "bitmap" ∨ name = "atom" ∨ name = "fun" ∨ name = "list" ∨ name = "tuple" ∨ name = "map")
    (h : NField E name w) : NestFields E [(.atom name, w)] := by
  refine ⟨fun q hq => ?_, fun name' w' h' => ?_⟩
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hq
    obtain ⟨rfl, -⟩ := lookup_one hv
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · obtain ⟨e, rfl⟩ := lookup_one h'
    simp only [Term.atom.injEq] at e
    subst e
    exact h

theorem nfield_bitmap4 {E : Term → Prop} : NField E "bitmap" (.integer 4) :=
  Or.inl ⟨by decide, by decide, by decide, by decide, Or.inl ⟨rfl, 4, rfl, by decide, by decide⟩⟩

theorem nest_list_bitmap {E : Term → Prop} {w : Term} (h : NField E "list" w) :
    NestFields E [(.atom "list", w), (.atom "bitmap", .integer 4)] := by
  refine ⟨fun q hq => ?_, fun name' w' h' => ?_⟩
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hq
    rcases lookup_two hv with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  · rcases lookup_two h' with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> simp only [Term.atom.injEq] at e <;> subst e
    · exact h
    · exact nfield_bitmap4

theorem nfield_tuple {E : Term → Prop} {k : Int} {t : String} (g : t = "open" ∨ t = "closed") {l : List Term}
    (hl : ∀ e ∈ l, E e) : NField E "tuple" (.tuple #[.integer k, .atom t, Term.list l]) := by
  refine Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))
  by_cases top : t = "open" ∧ l = []
  · obtain ⟨rfl, rfl⟩ := top
    exact Or.inl ⟨k, rfl⟩
  · refine Or.inr ⟨⟨k, t, l, rfl, g, hl⟩, fun ⟨k', e⟩ => top ?_⟩
    obtain ⟨-, e₂, e₃⟩ := tuple3_inj e
    simp only [Term.atom.injEq] at e₂
    exact ⟨e₂, list_inj e₃⟩

theorem nfield_list {E : Term → Prop} {k : Int} {h t : Term} (hh : E h) (ht : E t) :
    NField E "list" (.tuple #[.integer k, h, t]) :=
  Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, ⟨k, h, t, rfl, hh, ht⟩⟩)))

theorem nfield_fun {E : Term → Prop} {k : Int} {args : List Term} {ret : Term} (hargs : ∀ a ∈ args, E a)
    (hret : E ret) :
    NField E "fun" (.tuple #[.atom "union", .map [(.integer args.length, .tuple #[.integer k, Term.list args, ret])]]) := by
  refine Or.inr (Or.inl ⟨rfl, Bool.true, _, rfl, fun q v h => ?_⟩)
  simp only [mapLookup, List.find?_cons, List.find?_nil, equalExact_eq_decide] at h
  by_cases e : compareExact (fuel q (.integer args.length)) q (.integer args.length) = .eq
  · simp [e] at h
    subst h
    have : q = .integer args.length := (int_exact e).mpr rfl
    subst this
    exact ⟨args.length, rfl, k, args, ret, rfl, rfl, hargs, hret⟩
  · simp [e] at h

/-! The evaluation of equations. -/

open Classical in
/-- What `rec_node/3` makes of an argument: itself when a basic type, otherwise the node of the argument. -/
noncomputable def rn (k : Int) (S : List (Term × Term)) (a : Term) : Term :=
  if ElemTerm a then a else .tuple #[.integer k, a, .map S]

theorem rn_run {k : Int} {S : List (Term × Term)} {A : List Term} {F : Prop} {a : Term} (h : Syn (VarOf S) A F Bool.true a)
    (ma : a ∈ A) :
    Elixir.Module.Types.Descr.«rec_node/3» a (.integer k) (.map S) = .ok (rn k S a) ∧ REl k S A (rn k S a) := by
  by_cases b : ElemTerm a
  · simp only [rn, b, if_true]; exact ⟨rec_node_leaf b _ _, Or.inl b⟩
  · simp only [rn, b, if_false]; exact ⟨rec_node_head (h.head b) _ _, Or.inr ⟨a, ma, h.any, b, rfl⟩⟩

theorem el_term (k : Int) (S : List (Term × Term)) : REl k S A (.atom "term") := Or.inl (Or.inl rfl)

theorem elemTerm_nest {k : Int} {S : List (Term × Term)} {A : List Term} {x : Term} (h : ElemTerm x) : NestC (REl k S A) x := by
  rcases h with rfl | ⟨X, rfl, v⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨X, rfl, Basic.nest (el_term k S) (Valid.basic v).1⟩

/-- Unions of nested types over `REl`. -/
theorem union_nest {k : Int} {S : List (Term × Term)} {A : List Term} {a b : Term} (ha : NestC (REl k S A) a) (hb : NestC (REl k S A) b) :
    ∃ c, NestC (REl k S A) c ∧ ∀ m, 2 ≤ m → Elixir.Module.Types.Descr.«bare_union/2» (D m) a b = .ok c := by
  rcases ha with rfl | ⟨A, rfl, nA⟩
  · exact ⟨_, Or.inl rfl, fun m _ => by unfold Elixir.Module.Types.Descr.«bare_union/2»; rfl⟩
  rcases hb with rfl | ⟨B, rfl, nB⟩
  · exact ⟨_, Or.inl rfl, fun m _ => by unfold Elixir.Module.Types.Descr.«bare_union/2»; rfl⟩
  obtain ⟨U, run, nU, -⟩ := nest_union A B nA nB
  exact ⟨_, Or.inr ⟨U, rfl, nU⟩, fun m hm => run m hm⟩

/-- Intersections of nested types over `REl`. -/
theorem inter_nest {k : Int} {S : List (Term × Term)} {A : List Term} {a b : Term} (ha : NestC (REl k S A) a) (hb : NestC (REl k S A) b) :
    ∃ c, NestC (REl k S A) c ∧ ∀ m, 2 ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c := by
  rcases ha with rfl | ⟨A, rfl, nA⟩
  · exact ⟨b, hb, fun m _ => by unfold Elixir.Module.Types.Descr.«bare_intersection/2»; rfl⟩
  rcases hb with rfl | ⟨B, rfl, nB⟩
  · exact ⟨_, Or.inr ⟨A, rfl, nA⟩, fun m _ => inter_term_right _ _⟩
  obtain ⟨C, run, nC, -⟩ := nest_inter A B nA nB
  exact ⟨_, Or.inr ⟨C, rfl, nC⟩, fun m hm => run m hm⟩

/-- Differences of nested types over `REl`. -/
theorem diff_nest {k : Int} {S : List (Term × Term)} {A : List Term} {a b : Term} (ha : NestC (REl k S A) a) (hb : NestC (REl k S A) b) :
    ∃ c, NestC (REl k S A) c ∧ ∀ m, 3 ≤ m → Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b = .ok c := by
  obtain ⟨c, hc, run⟩ := (nestDiff (el_term k S) 0).diff ha hb
  exact ⟨c, hc, fun m hm => run m (by omega)⟩

theorem rec_eval_leaf {x : Term} (h : ElemTerm x) (d : Dispatcher) (key env : Term) :
    Elixir.Module.Types.Descr.«rec_eval/3» d x key env = .ok x := by
  rcases h with rfl | ⟨X, rfl, -⟩
  · unfold Elixir.Module.Types.Descr.«rec_eval/3»
    simp [Erlang.erlang.«is_map/1», Erlang.erlang.«==/2», Lynx.Except.orElse]
  · unfold Elixir.Module.Types.Descr.«rec_eval/3»
    simp [Erlang.erlang.«is_map/1», Lynx.Except.orElse]

theorem rec_eval_or (d : Dispatcher) (l r key env : Term) :
    Elixir.Module.Types.Descr.«rec_eval/3» d (.tuple #[.atom "or", l, r]) key env = (do
      let a ← Elixir.Module.Types.Descr.«rec_eval/3» d l key env
      let b ← Elixir.Module.Types.Descr.«rec_eval/3» d r key env
      Elixir.Module.Types.Descr.«bare_union/2» d a b) := by
  conv => lhs; unfold Elixir.Module.Types.Descr.«rec_eval/3»
  simp [Erlang.erlang.«is_map/1», Erlang.erlang.«==/2», Lynx.Except.orElse, Lynx.Except.andAlso,
    Erlang.erlang.«is_tuple/1», Erlang.erlang.«tuple_size/1», Erlang.erlang.«element/2», Erlang.erlang.«is_integer/1»,
    Lynx.Except.guard]

theorem rec_eval_and (d : Dispatcher) (l r key env : Term) :
    Elixir.Module.Types.Descr.«rec_eval/3» d (.tuple #[.atom "and", l, r]) key env = (do
      let a ← Elixir.Module.Types.Descr.«rec_eval/3» d l key env
      let b ← Elixir.Module.Types.Descr.«rec_eval/3» d r key env
      Elixir.Module.Types.Descr.«bare_intersection/2» d a b) := by
  conv => lhs; unfold Elixir.Module.Types.Descr.«rec_eval/3»
  simp [Erlang.erlang.«is_map/1», Erlang.erlang.«==/2», Lynx.Except.orElse, Lynx.Except.andAlso,
    Erlang.erlang.«is_tuple/1», Erlang.erlang.«tuple_size/1», Erlang.erlang.«element/2», Erlang.erlang.«is_integer/1»,
    Lynx.Except.guard]

theorem rec_eval_diff (d : Dispatcher) (l r key env : Term) :
    Elixir.Module.Types.Descr.«rec_eval/3» d (.tuple #[.atom "diff", l, r]) key env = (do
      let a ← Elixir.Module.Types.Descr.«rec_eval/3» d l key env
      let b ← Elixir.Module.Types.Descr.«rec_eval/3» d r key env
      Elixir.Module.Types.Descr.«bare_difference/2» d a b) := by
  conv => lhs; unfold Elixir.Module.Types.Descr.«rec_eval/3»
  simp [Erlang.erlang.«is_map/1», Erlang.erlang.«==/2», Lynx.Except.orElse, Lynx.Except.andAlso,
    Erlang.erlang.«is_tuple/1», Erlang.erlang.«tuple_size/1», Erlang.erlang.«element/2», Erlang.erlang.«is_integer/1»,
    Lynx.Except.guard]

theorem rec_eval_not (d : Dispatcher) (x key env : Term) :
    Elixir.Module.Types.Descr.«rec_eval/3» d (.tuple #[.atom "not", x]) key env = (do
      let a ← Elixir.Module.Types.Descr.«rec_eval/3» d x key env
      Elixir.Module.Types.Descr.«bare_difference/2» d (.atom "term") a) := by
  conv => lhs; unfold Elixir.Module.Types.Descr.«rec_eval/3»
  simp [Erlang.erlang.«is_map/1», Erlang.erlang.«==/2», Lynx.Except.orElse, Lynx.Except.andAlso,
    Erlang.erlang.«is_tuple/1», Erlang.erlang.«tuple_size/1», Erlang.erlang.«element/2», Erlang.erlang.«is_integer/1»,
    Lynx.Except.guard]

theorem rec_eval_list (d : Dispatcher) (x key env : Term) :
    Elixir.Module.Types.Descr.«rec_eval/3» d (.tuple #[.atom "list", x]) key env = (do
      let a ← Elixir.Module.Types.Descr.«rec_node/3» x key env
      Elixir.Module.Types.Descr.«list/1» d a) := by
  conv => lhs; unfold Elixir.Module.Types.Descr.«rec_eval/3»
  simp [Erlang.erlang.«is_map/1», Erlang.erlang.«==/2», Lynx.Except.orElse, Lynx.Except.andAlso,
    Erlang.erlang.«is_tuple/1», Erlang.erlang.«tuple_size/1», Erlang.erlang.«element/2», Erlang.erlang.«is_integer/1»,
    Lynx.Except.guard]

theorem rec_eval_nel (d : Dispatcher) (x key env : Term) :
    Elixir.Module.Types.Descr.«rec_eval/3» d (.tuple #[.atom "non_empty_list", x]) key env = (do
      let a ← Elixir.Module.Types.Descr.«rec_node/3» x key env
      Elixir.Module.Types.Descr.«non_empty_list/1» d a) := by
  conv => lhs; unfold Elixir.Module.Types.Descr.«rec_eval/3»
  simp [Erlang.erlang.«is_map/1», Erlang.erlang.«==/2», Lynx.Except.orElse, Lynx.Except.andAlso,
    Erlang.erlang.«is_tuple/1», Erlang.erlang.«tuple_size/1», Erlang.erlang.«element/2», Erlang.erlang.«is_integer/1»,
    Lynx.Except.guard]

theorem rec_eval_nelt (d : Dispatcher) (x y key env : Term) :
    Elixir.Module.Types.Descr.«rec_eval/3» d (.tuple #[.atom "non_empty_list", x, y]) key env = (do
      let a ← Elixir.Module.Types.Descr.«rec_node/3» x key env
      let b ← Elixir.Module.Types.Descr.«rec_node/3» y key env
      Elixir.Module.Types.Descr.«non_empty_list/2» d a b) := by
  conv => lhs; unfold Elixir.Module.Types.Descr.«rec_eval/3»
  simp [Erlang.erlang.«is_map/1», Erlang.erlang.«==/2», Lynx.Except.orElse, Lynx.Except.andAlso,
    Erlang.erlang.«is_tuple/1», Erlang.erlang.«tuple_size/1», Erlang.erlang.«element/2», Erlang.erlang.«is_integer/1»,
    Lynx.Except.guard]

theorem rec_eval_tuple (d : Dispatcher) (l key env : Term) :
    Elixir.Module.Types.Descr.«rec_eval/3» d (.tuple #[.atom "tuple", l]) key env = (do
      let a ← Erlang.lists.«map/2» d
        (.function false "Elixir.Module.Types.Descr" "-rec_eval/3-fun-0-" 1 #[env, key]) l
      Elixir.Module.Types.Descr.«tuple/1» a) := by
  conv => lhs; unfold Elixir.Module.Types.Descr.«rec_eval/3»
  simp [Erlang.erlang.«is_map/1», Erlang.erlang.«==/2», Lynx.Except.orElse, Lynx.Except.andAlso,
    Erlang.erlang.«is_tuple/1», Erlang.erlang.«tuple_size/1», Erlang.erlang.«element/2», Erlang.erlang.«is_integer/1»,
    Lynx.Except.guard]

theorem rec_eval_otuple (d : Dispatcher) (l key env : Term) :
    Elixir.Module.Types.Descr.«rec_eval/3» d (.tuple #[.atom "open_tuple", l]) key env = (do
      let a ← Erlang.lists.«map/2» d
        (.function false "Elixir.Module.Types.Descr" "-rec_eval/3-fun-1-" 1 #[env, key]) l
      Elixir.Module.Types.Descr.«open_tuple/1» a) := by
  conv => lhs; unfold Elixir.Module.Types.Descr.«rec_eval/3»
  simp [Erlang.erlang.«is_map/1», Erlang.erlang.«==/2», Lynx.Except.orElse, Lynx.Except.andAlso,
    Erlang.erlang.«is_tuple/1», Erlang.erlang.«tuple_size/1», Erlang.erlang.«element/2», Erlang.erlang.«is_integer/1»,
    Lynx.Except.guard]

theorem rec_eval_fun (d : Dispatcher) (l r key env : Term) :
    Elixir.Module.Types.Descr.«rec_eval/3» d (.tuple #[.atom "fun", l, r]) key env = (do
      let a ← Erlang.lists.«map/2» d
        (.function false "Elixir.Module.Types.Descr" "-rec_eval/3-fun-2-" 1 #[env, key]) l
      let b ← Elixir.Module.Types.Descr.«rec_node/3» r key env
      Elixir.Module.Types.Descr.«fun/2» d a b) := by
  conv => lhs; unfold Elixir.Module.Types.Descr.«rec_eval/3»
  simp [Erlang.erlang.«is_map/1», Erlang.erlang.«==/2», Lynx.Except.orElse, Lynx.Except.andAlso,
    Erlang.erlang.«is_tuple/1», Erlang.erlang.«tuple_size/1», Erlang.erlang.«element/2», Erlang.erlang.«is_integer/1»,
    Lynx.Except.guard]

theorem rec_eval_var (d : Dispatcher) (n key env : Term) :
    Elixir.Module.Types.Descr.«rec_eval/3» d (.tuple #[.atom "var", n]) key env = (do
      let a ← Erlang.erlang.«map_get/2» n env
      Elixir.Module.Types.Descr.«rec_eval/3» d a key env) := by
  conv => lhs; unfold Elixir.Module.Types.Descr.«rec_eval/3»
  simp [Erlang.erlang.«is_map/1», Erlang.erlang.«==/2», Lynx.Except.orElse, Lynx.Except.andAlso,
    Erlang.erlang.«is_tuple/1», Erlang.erlang.«tuple_size/1», Erlang.erlang.«element/2», Erlang.erlang.«is_integer/1»,
    Lynx.Except.guard]

theorem emptyList_elem : ElemTerm (.map [(.atom "bitmap", .integer 4)]) := by
  refine Or.inr ⟨_, rfl, ⟨fun q hq => ?_, fun w h => ?_, fun w h => ?_, fun S h => ?_⟩⟩
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hq
    exact Or.inl (lookup_one hv).1
  · obtain ⟨-, rfl⟩ := lookup_one h
    exact ⟨4, rfl, by decide, by decide⟩
  · have := (lookup_one h).1; simp only [Term.atom.injEq] at this; exact absurd this (by decide)
  · have := (lookup_one h).1; simp only [Term.atom.injEq] at this; exact absurd this (by decide)

theorem emptyList_tail : TailT (.map [(.atom "bitmap", .integer 4)]) :=
  Or.inr ⟨_, rfl, by simp [mapLookup]⟩

theorem el_tail {k : Int} {S : List (Term × Term)} {A : List Term} {t : Term} (h : REl k S A t) : t = .atom "term" ∨ TailT t := by
  rcases h with (rfl | ⟨X, rfl, v⟩) | ⟨a, -, -, -, rfl⟩
  · exact Or.inl rfl
  · refine Or.inr (Or.inr ⟨X, rfl, ?_⟩)
    cases hl : mapLookup X (.atom "list") with
    | none => rfl
    | some w =>
      rcases v.keys (.atom "list") (by simp [hl]) with e | e <;> simp only [Term.atom.injEq] at e <;> exact absurd e (by decide)
  · exact Or.inr (Or.inl ⟨k, a, S, rfl⟩)

theorem rn_map {k : Int} {S : List (Term × Term)} {A : List Term} {F : Prop} (nm : String) (hfn : ∀ x, Dispatcher.pure (D 0)
      (.function false "Elixir.Module.Types.Descr" nm 1 #[.map S, .integer k]) #[x] = Elixir.Module.Types.Descr.«rec_node/3» x (.integer k) (.map S))
    (hfm : ∀ m x, Dispatcher.pure (D m) (.function false "Elixir.Module.Types.Descr" nm 1 #[.map S, .integer k]) #[x] =
      Dispatcher.pure (D 0) (.function false "Elixir.Module.Types.Descr" nm 1 #[.map S, .integer k]) #[x])
    {l : List Term} (ml : ∀ a ∈ l, a ∈ A) (hl : ∀ a ∈ l, Syn (VarOf S) A F Bool.true a) (m : Nat) :
    Erlang.lists.«map/2» (D m) (.function false "Elixir.Module.Types.Descr" nm 1 #[.map S, .integer k]) (Term.list l) =
      .ok (Term.list (l.map (rn k S))) ∧ ∀ e ∈ l.map (rn k S), REl k S A e := by
  refine ⟨map_run _ _ _ (by simp [Erlang.erlang.«is_function/2»]) l fun x mx => ?_, fun e me => ?_⟩
  · rw [hfm, hfn]; exact (rn_run (hl x mx) (ml x mx)).1
  · obtain ⟨a, ma, rfl⟩ := List.mem_map.mp me
    exact (rn_run (hl a ma) (ml a ma)).2

theorem nest_tuple_map {k k' : Int} {S : List (Term × Term)} {t : String} (g : t = "open" ∨ t = "closed")
    {l : List Term} (hl : ∀ e ∈ l, REl k S A e) :
    NestC (REl k S A) (.map [(.atom "tuple", .tuple #[.integer k', .atom t, Term.list l])]) :=
  Or.inr ⟨_, rfl, nest_one (by simp) (nfield_tuple g hl)⟩

theorem map_get_lookup {S : List (Term × Term)} {n v : Term} (h : mapLookup S n = some v) :
    Erlang.erlang.«map_get/2» n (.map S) = .ok v := by
  simp only [mapLookup, Option.map_eq_some_iff] at h
  obtain ⟨e, he, rfl⟩ := h
  unfold Erlang.erlang.«map_get/2»
  simp only [he]

/-- Variables of an equation outside its constructors. -/
inductive Ung : Term → Term → Prop
  | var (n : Term) : Ung (.tuple #[.atom "var", n]) n
  | orl {l r m : Term} : Ung l m → Ung (.tuple #[.atom "or", l, r]) m
  | orr {l r m : Term} : Ung r m → Ung (.tuple #[.atom "or", l, r]) m
  | andl {l r m : Term} : Ung l m → Ung (.tuple #[.atom "and", l, r]) m
  | andr {l r m : Term} : Ung r m → Ung (.tuple #[.atom "and", l, r]) m
  | diffl {l r m : Term} : Ung l m → Ung (.tuple #[.atom "diff", l, r]) m
  | diffr {l r m : Term} : Ung r m → Ung (.tuple #[.atom "diff", l, r]) m
  | not {x m : Term} : Ung x m → Ung (.tuple #[.atom "not", x]) m

/-- Contractive equations, as `recursive_check/1` accepts them: a rank on their variables that decreases along the
variables of each equation outside its constructors, so no variable reaches itself without a constructor. -/
def Contractive (S : List (Term × Term)) (rank : Term → Nat) : Prop :=
  ∀ n v m, mapLookup S n = some v → Ung v m → rank m < rank n

/-- Equations evaluate to nested types over the basic types and the nodes of their arguments, when their variables
outside constructors have a lower rank than `r`. -/
theorem rec_eval_run (k : Int) (S : List (Term × Term)) {F : Prop}
    (env : ∀ n v, mapLookup S n = some v → Syn (VarOf S) A F Bool.false v) (rank : Term → Nat)
    (hc : Contractive S rank) (r : Nat) :
    ∀ {arg : Bool} {x : Term}, Syn (VarOf S) A F arg x → (∀ m, Ung x m → rank m < r) →
      ∃ res, NestC (REl k S A) res ∧ ∀ m, 3 ≤ m →
        Elixir.Module.Types.Descr.«rec_eval/3» (D m) x (.integer k) (.map S) = .ok res := by
  induction r using Nat.strongRecOn with
  | ind r IH =>
  intro arg x h
  induction h with
  | leaf _ e => intro _; exact ⟨_, elemTerm_nest e, fun m _ => rec_eval_leaf e _ _ _⟩
  | @var n _ hn =>
    intro bound
    obtain ⟨v, look⟩ := Option.isSome_iff_exists.mp hn
    obtain ⟨res, nres, run⟩ := IH (rank n) (bound n (Ung.var n)) (env n v look) fun m hm => hc n v m look hm
    exact ⟨res, nres, fun m hm => by rw [rec_eval_var, map_get_lookup look]; exact run m hm⟩
  | or _ hl hr ihl ihr =>
    intro bound
    obtain ⟨a, na, ra⟩ := ihl fun m h => bound m (Ung.orl h)
    obtain ⟨b, nb, rb⟩ := ihr fun m h => bound m (Ung.orr h)
    obtain ⟨c, nc, rc⟩ := union_nest na nb
    exact ⟨c, nc, fun m hm => by rw [rec_eval_or, ra m hm, rb m hm]; exact rc m (by omega)⟩
  | and _ hl hr ihl ihr =>
    intro bound
    obtain ⟨a, na, ra⟩ := ihl fun m h => bound m (Ung.andl h)
    obtain ⟨b, nb, rb⟩ := ihr fun m h => bound m (Ung.andr h)
    obtain ⟨c, nc, rc⟩ := inter_nest na nb
    exact ⟨c, nc, fun m hm => by rw [rec_eval_and, ra m hm, rb m hm]; exact rc m (by omega)⟩
  | diff _ hl hr ihl ihr =>
    intro bound
    obtain ⟨a, na, ra⟩ := ihl fun m h => bound m (Ung.diffl h)
    obtain ⟨b, nb, rb⟩ := ihr fun m h => bound m (Ung.diffr h)
    obtain ⟨c, nc, rc⟩ := diff_nest na nb
    exact ⟨c, nc, fun m hm => by rw [rec_eval_diff, ra m hm, rb m hm]; exact rc m hm⟩
  | not _ hx ih =>
    intro bound
    obtain ⟨a, na, ra⟩ := ih fun m h => bound m (Ung.not h)
    obtain ⟨c, nc, rc⟩ := diff_nest (Or.inl rfl) na
    exact ⟨c, nc, fun m hm => by rw [rec_eval_not, ra m hm]; exact rc m hm⟩
  | list _ mx hx _ =>
    intro _
    obtain ⟨rr, el⟩ := rn_run (k := k) hx mx
    obtain ⟨k', run⟩ := list_descr_run _ _ el.static emptyList_tail (ElemTerm.static emptyList_elem) Bool.true
    refine ⟨_, Or.inr ⟨_, rfl, nest_list_bitmap (nfield_list (k := k') el (Or.inl emptyList_elem))⟩, fun m hm => ?_⟩
    rw [rec_eval_list, rr]
    simpa [Elixir.Module.Types.Descr.«list/1», boolAtom] using run m
  | nel _ mx hx _ =>
    intro _
    obtain ⟨rr, el⟩ := rn_run (k := k) hx mx
    obtain ⟨k', run⟩ := list_descr_run _ _ el.static emptyList_tail (ElemTerm.static emptyList_elem) Bool.false
    refine ⟨_, Or.inr ⟨_, rfl, nest_one (by simp) (nfield_list (k := k') el (Or.inl emptyList_elem))⟩, fun m hm => ?_⟩
    rw [rec_eval_nel, rr]
    simpa [Elixir.Module.Types.Descr.«non_empty_list/1», Elixir.Module.Types.Descr.«non_empty_list/2», boolAtom]
      using run m
  | nelt _ mx my hx hy _ _ =>
    intro _
    obtain ⟨rr, el⟩ := rn_run (k := k) hx mx
    obtain ⟨rt, et⟩ := rn_run (k := k) hy my
    rcases el_tail et with top | tail
    · refine ⟨_, Or.inr ⟨_, rfl, nest_one (by simp) (nfield_list (k := 46675407) (el_term k S) (el_term k S))⟩, fun m hm => ?_⟩
      rw [rec_eval_nelt, rr, rt]
      simp only [Lynx.Except.ok_bind, top, Elixir.Module.Types.Descr.«non_empty_list/2»]
      exact list_descr_term m _ el.static
    · obtain ⟨k', run⟩ := list_descr_run _ _ el.static tail et.static Bool.false
      refine ⟨_, Or.inr ⟨_, rfl, nest_one (by simp) (nfield_list (k := k') el et)⟩, fun m hm => ?_⟩
      rw [rec_eval_nelt, rr, rt]
      simpa [Elixir.Module.Types.Descr.«non_empty_list/2», boolAtom] using run m
  | tuple _ ml hl _ =>
    intro _
    have mp := rn_map (k := k) (S := S) "-rec_eval/3-fun-0-" (fun x => by rw [Erlang.program.«Elixir.Module.Types.Descr:-rec_eval/3-fun-0-/1».pure]; rfl) (fun m x => by rw [Erlang.program.«Elixir.Module.Types.Descr:-rec_eval/3-fun-0-/1».pure, Erlang.program.«Elixir.Module.Types.Descr:-rec_eval/3-fun-0-/1».pure]) ml hl
    obtain ⟨k', run, -⟩ := rtuple_run "closed" (Or.inr rfl) _ fun e me => ((mp 0).2 e me).static
    refine ⟨_, nest_tuple_map (k' := k') (Or.inr rfl) (mp 0).2, fun m hm => ?_⟩
    rw [rec_eval_tuple, (mp m).1]
    simpa [Elixir.Module.Types.Descr.«tuple/1»] using run
  | otuple _ ml hl _ =>
    intro _
    have mp := rn_map (k := k) (S := S) "-rec_eval/3-fun-1-" (fun x => by rw [Erlang.program.«Elixir.Module.Types.Descr:-rec_eval/3-fun-1-/1».pure]; rfl) (fun m x => by rw [Erlang.program.«Elixir.Module.Types.Descr:-rec_eval/3-fun-1-/1».pure, Erlang.program.«Elixir.Module.Types.Descr:-rec_eval/3-fun-1-/1».pure]) ml hl
    obtain ⟨k', run, -⟩ := rtuple_run "open" (Or.inl rfl) _ fun e me => ((mp 0).2 e me).static
    refine ⟨_, nest_tuple_map (k' := k') (Or.inl rfl) (mp 0).2, fun m hm => ?_⟩
    rw [rec_eval_otuple, (mp m).1]
    simpa [Elixir.Module.Types.Descr.«open_tuple/1», Elixir.Module.Types.Descr.«open_tuple/2»] using run
  | fn _ _ ml hl mr hr _ _ =>
    intro _
    have mp := rn_map (k := k) (S := S) "-rec_eval/3-fun-2-" (fun x => by rw [Erlang.program.«Elixir.Module.Types.Descr:-rec_eval/3-fun-2-/1».pure]; rfl) (fun m x => by rw [Erlang.program.«Elixir.Module.Types.Descr:-rec_eval/3-fun-2-/1».pure, Erlang.program.«Elixir.Module.Types.Descr:-rec_eval/3-fun-2-/1».pure]) ml hl
    obtain ⟨rr, er⟩ := rn_run (k := k) hr mr
    obtain ⟨k', run⟩ := fun_run _ (fun e me => ((mp 0).2 e me).static) _ er.static
    refine ⟨_, Or.inr ⟨_, rfl, nest_one (by simp) (nfield_fun (k := k') (mp 0).2 er)⟩, fun m hm => ?_⟩
    rw [rec_eval_fun, (mp m).1, rr]
    simpa using run m (by omega)

theorem syn_var_inv {Nm : Term → Prop} {A : List Term} {F : Prop} {arg : Bool} {x n : Term} (h : Syn Nm A F arg x)
    (hx : x = .tuple #[.atom "var", n]) : Nm n := by
  cases h with
  | var _ h' =>
    have := congrArg (fun a : Array Term => a[1]?) (Term.tuple.inj hx)
    simp at this; subst this; exact h'
  | leaf _ e => subst hx; rcases e with e | ⟨X, e, -⟩ <;> simp at e
  | _ => simp at hx

theorem syn_bin_inv {Nm : Term → Prop} {A : List Term} {F : Prop} {arg : Bool} {x : Term} (h : Syn Nm A F arg x) {tag : String}
    (ht : tag = "or" ∨ tag = "and" ∨ tag = "diff") {l r : Term} (hx : x = .tuple #[.atom tag, l, r]) :
    Syn Nm A F Bool.false l ∧ Syn Nm A F Bool.false r := by
  cases h with
  | leaf _ e => subst hx; rcases e with e | ⟨X, e, -⟩ <;> simp at e
  | or _ hl hr | and _ hl hr | diff _ hl hr =>
    obtain ⟨-, e₂, e₃⟩ := tuple3_inj hx
    subst e₂ e₃
    exact ⟨hl, hr⟩
  | var _ _ | not _ _ | list _ _ | nel _ _ | tuple _ _ | otuple _ _ =>
    have := congrArg (fun a : Array Term => a.size) (Term.tuple.inj hx); simp at this
  | nelt _ _ _ | fn _ _ _ _ =>
    obtain ⟨e₁, -, -⟩ := tuple3_inj hx
    simp only [Term.atom.injEq] at e₁
    subst e₁
    rcases ht with h | h | h <;> simp at h

theorem syn_not_inv {Nm : Term → Prop} {A : List Term} {F : Prop} {arg : Bool} {x y : Term} (h : Syn Nm A F arg x)
    (hx : x = .tuple #[.atom "not", y]) : Syn Nm A F Bool.false y := by
  cases h with
  | leaf _ e => subst hx; rcases e with e | ⟨X, e, -⟩ <;> simp at e
  | not _ hy =>
    have := congrArg (fun a : Array Term => a[1]?) (Term.tuple.inj hx)
    simp at this; subst this; exact hy
  | var _ _ | list _ _ | nel _ _ | tuple _ _ | otuple _ _ =>
    have := congrArg (fun a : Array Term => a[0]?) (Term.tuple.inj hx); simp at this
  | _ => have := congrArg (fun a : Array Term => a.size) (Term.tuple.inj hx); simp at this

theorem ung_var {Nm : Term → Prop} {A : List Term} {F : Prop} {m : Term} : ∀ {x : Term}, Ung x m → ∀ {arg : Bool}, Syn Nm A F arg x → Nm m := by
  intro x u
  induction u with
  | var n => intro arg h; exact syn_var_inv h rfl
  | orl _ ih => intro arg h; exact ih (syn_bin_inv h (Or.inl rfl) rfl).1
  | orr _ ih => intro arg h; exact ih (syn_bin_inv h (Or.inl rfl) rfl).2
  | andl _ ih => intro arg h; exact ih (syn_bin_inv h (Or.inr (Or.inl rfl)) rfl).1
  | andr _ ih => intro arg h; exact ih (syn_bin_inv h (Or.inr (Or.inl rfl)) rfl).2
  | diffl _ ih => intro arg h; exact ih (syn_bin_inv h (Or.inr (Or.inr rfl)) rfl).1
  | diffr _ ih => intro arg h; exact ih (syn_bin_inv h (Or.inr (Or.inr rfl)) rfl).2
  | not _ ih => intro arg h; exact ih (syn_not_inv h rfl)

/-- Equations as `recursive_check/1` accepts them: right-hand sides over their variables, contractive. -/
def EnvOk (F : Prop) (S : List (Term × Term)) (A : List Term) : Prop :=
  (∀ n v, mapLookup S n = some v → Syn (VarOf S) A F Bool.false v) ∧ (∀ a ∈ A, Syn (VarOf S) A F Bool.true a) ∧
    ∃ (rank : Term → Nat) (R : Nat), Contractive S rank ∧ ∀ n, VarOf S n → rank n < R

/-- Nodes of arguments of contractive equations expand to nested types over the basic types and nodes of the same
equations. -/
theorem rexpand_node_run {k : Int} {S : List (Term × Term)} {A : List Term} {F : Prop} (env : EnvOk F S A) {a : Term} {arg : Bool}
    (ha : Syn (VarOf S) A F arg a) :
    ∃ r, NestC (REl k S A) r ∧ ∀ m, 3 ≤ m →
      Elixir.Module.Types.Descr.«expand_node/1» (D m) (.tuple #[.integer k, a, .map S]) = .ok r := by
  have unf : ∀ m, Elixir.Module.Types.Descr.«expand_node/1» (D m) (.tuple #[.integer k, a, .map S]) =
      Elixir.Module.Types.Descr.«rec_eval/3» (D m) a (.integer k) (.map S) := by
    intro m
    unfold Elixir.Module.Types.Descr.«expand_node/1»
    simp [Erlang.erlang.«is_integer/1», Erlang.erlang.«is_map/1», Lynx.Except.andAlso]
  obtain ⟨eqs, -, rank, R, hc, hR⟩ := env
  obtain ⟨r, nr, run⟩ := rec_eval_run k S eqs rank hc R ha fun m h => hR m (ung_var h ha)
  exact ⟨r, nr, fun m hm => by rw [unf]; exact run m hm⟩

end Elixir.STTDescrProofsTest.Nest
