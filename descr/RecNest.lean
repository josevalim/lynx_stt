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

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Termination of the checks that walk BDDs under seen sets. The checks key their seen sets by BDDs they compute,
and every BDD they compute is ordered, holds literals out of a finite list, and has node hashes in a finite range: so
the keys come out of a finite universe, and each step that adds one shrinks what is left of it. -/

/-! The literals a BDD may still hold below a node, out of a finite list of literals. -/

open Classical in
/-- How many literals of `Lit` satisfy `ok`. -/
noncomputable def cnt (Lit : List Term) (ok : Term → Prop) : Nat := Lit.countP fun t => decide (ok t)

theorem countP_lt {p q : Term → Bool} : ∀ (L : List Term), (∀ x ∈ L, q x = Bool.true → p x = Bool.true) →
    ∀ y ∈ L, p y = Bool.true → q y = Bool.false → L.countP q < L.countP p := by
  intro L
  induction L with
  | nil => intro _ y my; simp at my
  | cons x xs ih =>
    intro sub y my py qy
    have sub' : ∀ z ∈ xs, q z = Bool.true → p z = Bool.true := fun z mz => sub z (List.mem_cons_of_mem _ mz)
    have le : xs.countP q ≤ xs.countP p := List.countP_mono_left fun z mz h => sub' z mz h
    rcases List.mem_cons.mp my with rfl | my
    · simp only [List.countP_cons, py, qy]; simp; omega
    · have lt := ih sub' y my py qy
      simp only [List.countP_cons]
      cases hq : q x <;> cases hp : p x <;> simp
      · omega
      · omega
      · exact absurd (sub x List.mem_cons_self hq) (by simp [hp])
      · omega

open Classical in
theorem cnt_above {Lit : List Term} {ok : Term → Prop} {lit : Term} (ml : lit ∈ Lit) (okl : ok lit) :
    cnt Lit (Above ok lit) + 1 ≤ cnt Lit ok := by
  unfold cnt
  have := countP_lt (p := fun t => decide (ok t)) (q := fun t => decide (Above ok lit t)) Lit
    (fun x _ h => by simp only [decide_eq_true_eq] at h ⊢; exact h.1) lit ml (by simpa using okl)
    (by simp [Above])
  exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.le_of_eq (by congr; funext t; exact decide_eq_decide.mpr Iff.rfl)) this)

open Classical in
theorem cnt_pos {Lit : List Term} {ok : Term → Prop} {lit : Term} (ml : lit ∈ Lit) (okl : ok lit) :
    1 ≤ cnt Lit ok := by
  unfold cnt
  exact List.countP_pos_iff.mpr ⟨lit, ml, by simpa using okl⟩

/-! Hashes of BDD nodes: `bdd_node_new/4` masks them to 32 bits, so the nodes it builds have bounded hashes. -/

theorem bind_ok_inv {α β : Type} {x : Except Exception α} {f : α → Except Exception β} {r : β}
    (h : (x >>= f) = .ok r) : ∃ v, x = .ok v ∧ f v = .ok r := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok v => exact ⟨v, rfl, h⟩

theorem band_mask_bound {z r : Term} (h : Erlang.erlang.«band/2» z (.integer 4294967295) = .ok r) :
    ∃ k : Int, r = .integer k ∧ 0 ≤ k ∧ k < 2 ^ 32 := by
  cases z with
  | integer x =>
    rw [band_int] at h
    cases h
    refine ⟨_, rfl, ?_⟩
    cases x with
    | ofNat x =>
      have := Nat.lt_of_le_of_lt (Nat.and_le_right (n := x) (m := 4294967295)) (by decide : 4294967295 < 2 ^ 32)
      simp only [bandI, Int.ofNat_eq_coe]; omega
    | negSucc x =>
      have := Nat.xor_lt_two_pow (x := 4294967295) (y := 4294967295 &&& x) (n := 32) (by decide)
        (Nat.lt_of_le_of_lt Nat.and_le_left (by decide))
      simp only [bandI, Int.ofNat_eq_coe]; omega
  | _ => simp [Erlang.erlang.«band/2»] at h

/-- Nodes `bdd_node_new/4` builds have hashes in `[0, 2^32)`. -/
theorem node_new_bounded {lit c u d t : Term} (h : Elixir.Module.Types.Descr.«bdd_node_new/4» lit c u d = .ok t) :
    ∃ k : Int, t = .tuple #[.integer k, lit, c, u, d] ∧ 0 ≤ k ∧ k < 2 ^ 32 := by
  unfold Elixir.Module.Types.Descr.«bdd_node_new/4» at h
  obtain ⟨hash, run, ht⟩ := bind_ok_inv h
  simp only [pure, Except.pure, Except.ok.injEq] at ht
  subst ht
  unfold Elixir.Module.Types.Descr.«bdd_compute_hash/4» at run
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  obtain ⟨k, rfl, lo, hi⟩ := band_mask_bound run
  exact ⟨k, rfl, lo, hi⟩


/-! A finite universe of BDDs: ordered, with literals in a list, and node hashes in a range. -/

/-- The node hashes of a BDD lie in `(-N, N)`. -/
def HashB (N : Nat) : Term → Prop
  | .tuple ⟨[.integer h, _, c, u, d]⟩ => h.natAbs < N ∧ HashB N c ∧ HashB N u ∧ HashB N d
  | _ => True
termination_by b => sizeOf b
decreasing_by
  all_goals (try simp_wf)
  all_goals (try simp only [Term.tuple.sizeOf_spec, Array.mk.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec])
  all_goals omega

theorem hashB_node {N : Nat} {h : Int} {lit c u d : Term} :
    HashB N (.tuple #[.integer h, lit, c, u, d]) ↔ h.natAbs < N ∧ HashB N c ∧ HashB N u ∧ HashB N d := by
  rw [HashB]

/-- The integers of `(-N, N)`. -/
def ints (N : Nat) : List Int := (List.range N).flatMap fun (i : Nat) => ([(i : Int), -(i : Int)] : List Int)

theorem mem_ints {N : Nat} {h : Int} (lt : h.natAbs < N) : h ∈ ints N := by
  simp only [ints, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_nil_iff, or_false]
  refine ⟨h.natAbs, lt, ?_⟩
  omega

theorem filter_above_lt {L : List Term} {lit : Term} (ml : lit ∈ L) :
    (L.filter fun t => decide (compare (fuel lit t) lit t = .lt)).length < L.length := by
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨lit, ml, by simp⟩

/-- The ordered BDDs whose literals are in `L` and whose node hashes lie in `(-N, N)`, with `n` bounding how many
literals a path may hold. -/
def bddsF (N : Nat) : Nat → List Term → List Term
  | 0, _ => [.atom "bdd_top", .atom "bdd_bot"]
  | n + 1, L => .atom "bdd_top" :: .atom "bdd_bot" :: (L ++ L.flatMap fun lit =>
    (ints N).flatMap fun h =>
      (bddsF N n (L.filter fun t => decide (compare (fuel lit t) lit t = .lt))).flatMap fun c =>
        (bddsF N n (L.filter fun t => decide (compare (fuel lit t) lit t = .lt))).flatMap fun u =>
          (bddsF N n (L.filter fun t => decide (compare (fuel lit t) lit t = .lt))).map fun d =>
            .tuple #[.integer h, lit, c, u, d])

/-- The ordered BDDs whose literals are in `L` and whose node hashes lie in `(-N, N)`. -/
def bdds (N : Nat) (L : List Term) : List Term := bddsF N L.length L

theorem mem_bddsF {N : Nat} {ok : Term → Prop} {b : Term} (wb : Bdd ok b) :
    ∀ (n : Nat) (L : List Term), L.length ≤ n → (∀ t, ok t → t ∈ L) → HashB N b → b ∈ bddsF N n L := by
  refine Bdd.induction (P := fun ok b => ∀ (n : Nat) (L : List Term), L.length ≤ n → (∀ t, ok t → t ∈ L) →
    HashB N b → b ∈ bddsF N n L) ?_ ?_ ?_ ?_ ok b wb
  · intro _ n L _ _ _; cases n <;> simp [bddsF]
  · intro _ n L _ _ _; cases n <;> simp [bddsF]
  · intro ok k x y okl n L len sub _
    cases n with
    | zero => have := sub _ okl; cases L <;> simp_all
    | succ n =>
      simp only [bddsF]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (sub _ okl)))
  · intro ok h lit c u d _ okl _ _ _ ic iu id n L len sub hb
    rw [hashB_node] at hb
    obtain ⟨hh, hc, hu, hd⟩ := hb
    have ml := sub _ okl
    cases n with
    | zero => cases L <;> simp_all
    | succ n =>
    have below : ∀ t, Above ok lit t → t ∈ L.filter fun t => decide (compare (fuel lit t) lit t = .lt) :=
      fun t ht => List.mem_filter.mpr ⟨sub t ht.1, by simpa using ht.2⟩
    have lt := filter_above_lt ml
    have len' : (L.filter fun t => decide (compare (fuel lit t) lit t = .lt)).length ≤ n := by omega
    simp only [bddsF]
    refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ ?_))
    refine List.mem_flatMap.mpr ⟨lit, ml, ?_⟩
    refine List.mem_flatMap.mpr ⟨h, mem_ints hh, ?_⟩
    refine List.mem_flatMap.mpr ⟨c, ic n _ len' below hc, ?_⟩
    refine List.mem_flatMap.mpr ⟨u, iu n _ len' below hu, ?_⟩
    exact List.mem_map.mpr ⟨d, id n _ len' below hd, rfl⟩

/-- Every ordered BDD over `L` with hashes in `(-N, N)` is one of `bdds N L`. -/
theorem mem_bdds {N : Nat} {ok : Term → Prop} {b : Term} (wb : Bdd ok b) (L : List Term)
    (sub : ∀ t, ok t → t ∈ L) (hb : HashB N b) : b ∈ bdds N L :=
  mem_bddsF wb L.length L (Nat.le_refl _) sub hb

/-! Seen sets over a finite universe of keys: adding a key of the universe that is not seen yet shrinks what is
left of it. -/

/-- Whether the seen set `S` holds the key `k`, as `is_map_key/2` finds it. -/
def seenK (S : List (Term × Term)) (k : Term) : Bool :=
  S.any fun e => decide (compareExact (fuel k e.1) k e.1 = .eq)

/-- How many keys of the universe `U` the seen set `S` does not hold yet. -/
def left (U : List Term) (S : List (Term × Term)) : Nat := U.countP fun k => !seenK S k

theorem seenK_append {S : List (Term × Term)} {k k' : Term} :
    seenK (S ++ [(k', .atom "true")]) k = (seenK S k || decide (compareExact (fuel k k') k k' = .eq)) := by
  simp [seenK, List.any_append]

/-- Seeing a key of the universe that is not seen yet leaves fewer keys to see. -/
theorem left_lt {U : List Term} {S : List (Term × Term)} {k : Term} (mk : k ∈ U) (fresh : seenK S k = Bool.false) :
    left U (S ++ [(k, .atom "true")]) < left U S := by
  unfold left
  refine countP_lt (p := fun k' => !seenK S k') (q := fun k' => !seenK (S ++ [(k, .atom "true")]) k') U
    (fun x _ h => ?_) k mk (by simp [fresh]) (by simp [seenK_append])
  simp only [seenK_append, Bool.not_or, Bool.and_eq_true] at h
  exact h.1

theorem left_le {U : List Term} {S : List (Term × Term)} (k : Term) :
    left U (S ++ [(k, .atom "true")]) ≤ left U S := by
  unfold left
  refine List.countP_mono_left fun x _ h => ?_
  simp only [seenK_append, Bool.not_or, Bool.and_eq_true] at h
  exact h.1

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Hashes of BDD nodes stay bounded. Every BDD node the BDD operations build comes from `bdd_node_new/4`, which masks
its hash to 32 bits, and every other node they return is a node of their arguments. So when the BDD nodes of the
arguments, at any depth, have hashes in `(-N, N)` for some `N ≥ 2^32`, so do those of the results. The proofs go by
fixed-point induction on the translated functions, one unfolding at a time. -/

/-- Every BDD node inside a term, at any depth, has a hash in `(-N, N)`. -/
inductive HashD (N : Nat) (Lf : Term → Prop) : Term → Prop
  | integer (i : Int) : HashD N Lf (.integer i)
  | float (f : FiniteFloat) : HashD N Lf (.float f)
  | atom (s : String) : HashD N Lf (.atom s)
  | reference (r : List Nat) : HashD N Lf (.reference r)
  | function (e : Bool) (m n : String) (a : Nat) (caps : Array Term) : (∀ x ∈ caps.toList, HashD N Lf x) →
      HashD N Lf (.function e m n a caps)
  | pid (p : PID) : HashD N Lf (.pid p)
  | tuple (l : List Term) : (∀ x ∈ l, HashD N Lf x) →
      (∀ (h : Int) (a b c d : Term), l = [.integer h, a, b, c, d] → h.natAbs < N) →
      (∀ (k : Int) (x y : Term), l = [.integer k, x, y] → Lf (.tuple ⟨l⟩)) → HashD N Lf (.tuple ⟨l⟩)
  | map (es : List (Term × Term)) : (∀ e ∈ es, HashD N Lf e.1) → (∀ e ∈ es, HashD N Lf e.2) →
      (∀ e ∈ es, ∀ i : Int, e.1 = .integer i → i.natAbs < N) → HashD N Lf (.map es)
  | nil : HashD N Lf .nil
  | cons (a b : Term) : HashD N Lf a → HashD N Lf b → HashD N Lf (.cons a b)
  | bitstring (bs : ByteArray) (lb : Fin 8) (v : Bitstring.Valid bs lb) : HashD N Lf (.bitstring bs lb v)

theorem hashD_tuple {N : Nat} {Lf : Term → Prop} {l : List Term} :
    HashD N Lf (.tuple ⟨l⟩) ↔ (∀ x ∈ l, HashD N Lf x) ∧
      (∀ (h : Int) (a b c d : Term), l = [.integer h, a, b, c, d] → h.natAbs < N) ∧
      (∀ (k : Int) (x y : Term), l = [.integer k, x, y] → Lf (.tuple ⟨l⟩)) := by
  constructor
  · intro h; cases h; exact ⟨by assumption, by assumption, by assumption⟩
  · intro ⟨h₁, h₂, h₃⟩; exact .tuple l h₁ h₂ h₃

@[simp] theorem hashD_tuple5 {N : Nat} {Lf : Term → Prop} {h : Int} {a b c d : Term} :
    HashD N Lf (.tuple #[.integer h, a, b, c, d]) ↔ h.natAbs < N ∧ HashD N Lf a ∧ HashD N Lf b ∧ HashD N Lf c ∧ HashD N Lf d := by
  rw [show (#[.integer h, a, b, c, d] : Array Term) = ⟨[.integer h, a, b, c, d]⟩ from rfl, hashD_tuple]
  constructor
  · rintro ⟨all, hh, -⟩
    exact ⟨hh h a b c d rfl, all _ (by simp), all _ (by simp), all _ (by simp), all _ (by simp)⟩
  · rintro ⟨hh, ha, hb, hc, hd⟩
    refine ⟨fun x mx => ?_, fun h' a' b' c' d' e => ?_, fun k x y e => by simp at e⟩
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at mx
      rcases mx with rfl | rfl | rfl | rfl | rfl
      · exact .integer _
      all_goals assumption
    · simp only [List.cons.injEq, Term.integer.injEq] at e
      obtain ⟨rfl, -⟩ := e; exact hh

@[simp] theorem hashD_atom {N : Nat} {Lf : Term → Prop} {s : String} : HashD N Lf (.atom s) := .atom s
@[simp] theorem hashD_integer {N : Nat} {Lf : Term → Prop} {i : Int} : HashD N Lf (.integer i) := .integer i
@[simp] theorem hashD_nil {N : Nat} {Lf : Term → Prop} : HashD N Lf .nil := .nil

theorem hashD_tuple3 {N : Nat} {Lf : Term → Prop} {a b c : Term} :
    HashD N Lf (.tuple #[a, b, c]) ↔ HashD N Lf a ∧ HashD N Lf b ∧ HashD N Lf c ∧
      (∀ k : Int, a = .integer k → Lf (.tuple #[a, b, c])) := by
  rw [show (#[a, b, c] : Array Term) = ⟨[a, b, c]⟩ from rfl, hashD_tuple]
  constructor
  · rintro ⟨all, -, lf⟩
    exact ⟨all _ (by simp), all _ (by simp), all _ (by simp), fun k e => lf k b c (by rw [e])⟩
  · rintro ⟨ha, hb, hc, lf⟩
    refine ⟨fun x mx => ?_, fun h' a' b' c' d' e => by simp at e, fun k x y e => ?_⟩
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at mx
      rcases mx with rfl | rfl | rfl <;> assumption
    · simp only [List.cons.injEq] at e
      exact lf k e.1

theorem hashD_mem {N : Nat} {Lf : Term → Prop} {l : List Term} {x : Term} (h : HashD N Lf (.tuple ⟨l⟩)) (m : x ∈ l) : HashD N Lf x :=
  (hashD_tuple.mp h).1 x m

/-- Computations whose returns keep node hashes in `(-N, N)`. -/
@[irreducible] def RetD (N : Nat) (Lf : Term → Prop) (e : Except Exception Term) : Prop := ∀ v, e = .ok v → HashD N Lf v

theorem retD_iff {N : Nat} {Lf : Term → Prop} {e : Except Exception Term} : RetD N Lf e ↔ ∀ v, e = .ok v → HashD N Lf v := by
  unfold RetD; rfl

theorem RetD.pure {N : Nat} {Lf : Term → Prop} {x : Term} (h : HashD N Lf x) : RetD N Lf (pure x) := by
  rw [retD_iff]; intro v e; cases e; exact h

theorem RetD.ok {N : Nat} {Lf : Term → Prop} {x : Term} (h : HashD N Lf x) : RetD N Lf (.ok x) := by
  rw [retD_iff]; intro v e; cases e; exact h

theorem RetD.error {N : Nat} {Lf : Term → Prop} {x : Exception} : RetD N Lf (.error x) := by
  rw [retD_iff]; intro v e; cases e

theorem RetD.bind {N : Nat} {Lf : Term → Prop} {e : Except Exception Term} {f : Term → Except Exception Term} (he : RetD N Lf e)
    (hf : ∀ x, HashD N Lf x → RetD N Lf (f x)) : RetD N Lf (e >>= f) := by
  rw [retD_iff] at he ⊢
  intro v h
  cases e with
  | error x => cases h
  | ok x => exact retD_iff.mp (hf x (he x rfl)) v h

theorem RetD.guard {N : Nat} {Lf : Term → Prop} {c : Except Exception Term} {body next : Unit → Except Exception Term}
    (hb : RetD N Lf (body ())) (hn : RetD N Lf (next ())) : RetD N Lf (Lynx.Except.guard c body next) := by
  rw [retD_iff] at hb hn ⊢
  intro v h
  rw [Lynx.Except.guard_eq] at h
  cases c with
  | error x =>
    cases x <;> simp only [Lynx.Except.tryWith] at h <;> first | exact hn v h | cases h
  | ok x =>
    simp only [Lynx.Except.tryWith] at h
    split at h
    · exact hb v h
    · exact hn v h

/-- Computations that only return atoms. -/
theorem RetD.atoms {N : Nat} {Lf : Term → Prop} {e : Except Exception Term} (h : ∀ v, e = .ok v → ∃ s, v = .atom s) : RetD N Lf e := by
  rw [retD_iff]; intro v e'; obtain ⟨s, rfl⟩ := h v e'; exact .atom s

theorem node_new_hashD {N : Nat} {Lf : Term → Prop} (hN : 2 ^ 32 ≤ N) {lit c u d : Term} (hl : HashD N Lf lit) (hc : HashD N Lf c)
    (hu : HashD N Lf u) (hd : HashD N Lf d) : RetD N Lf (Elixir.Module.Types.Descr.«bdd_node_new/4» lit c u d) := by
  rw [retD_iff]; intro t h
  obtain ⟨k, rfl, lo, hi⟩ := node_new_bounded h
  simp only [hashD_tuple5]
  exact ⟨by omega, hl, hc, hu, hd⟩

theorem RetD.lt {N : Nat} {Lf : Term → Prop} {a b : Term} : RetD N Lf (Erlang.erlang.«</2» a b) :=
  RetD.ok (by split <;> exact .atom _)
theorem RetD.gt {N : Nat} {Lf : Term → Prop} {a b : Term} : RetD N Lf (Erlang.erlang.«>/2» a b) :=
  RetD.ok (by split <;> exact .atom _)
theorem RetD.eqv {N : Nat} {Lf : Term → Prop} {a b : Term} : RetD N Lf (Erlang.erlang.«==/2» a b) :=
  RetD.ok (by split <;> exact .atom _)
theorem RetD.exact {N : Nat} {Lf : Term → Prop} {a b : Term} : RetD N Lf (Erlang.erlang.«=:=/2» a b) :=
  RetD.ok (by split <;> exact .atom _)

theorem RetD.andAlso {N : Nat} {Lf : Term → Prop} {l r : Except Exception Term} {bb : Bool} (hr : RetD N Lf r) :
    RetD N Lf (Lynx.Except.andAlso l r bb) := by
  rw [retD_iff] at hr ⊢
  intro v h
  cases l with
  | error x => cases h
  | ok x =>
    change (match x with
      | .atom "true" => r
      | .atom "false" => .ok (.atom "false")
      | other => .error _) = .ok v at h
    split at h
    · exact hr v h
    · cases h; exact .atom _
    · cases h

theorem RetD.orElse {N : Nat} {Lf : Term → Prop} {l r : Except Exception Term} {bb : Bool} (hr : RetD N Lf r) :
    RetD N Lf (Lynx.Except.orElse l r bb) := by
  rw [retD_iff] at hr ⊢
  intro v h
  cases l with
  | error x => cases h
  | ok x =>
    change (match x with
      | .atom "true" => Except.ok (Term.atom "true")
      | .atom "false" => r
      | other => Except.error _) = Except.ok v at h
    split at h
    · cases h; exact .atom _
    · exact hr v h
    · cases h

/-- Postconditions of a translated function of two arguments: node hashes of returns stay in `(-N, N)`. -/
def Post2 (N : Nat) (Lf : Term → Prop) (f : Term → Term → Except Exception Term) : Prop :=
  ∀ a b v, f a b = .ok v → HashD N Lf a → HashD N Lf b → HashD N Lf v

theorem RetD.post2 {N : Nat} {Lf : Term → Prop} {f : Term → Term → Except Exception Term} (h : Post2 N Lf f) {a b : Term}
    (ha : HashD N Lf a) (hb : HashD N Lf b) : RetD N Lf (f a b) := retD_iff.mpr fun v e => h a b v e ha hb

def Post1 (N : Nat) (Lf : Term → Prop) (f : Term → Except Exception Term) : Prop :=
  ∀ a v, f a = .ok v → HashD N Lf a → HashD N Lf v

def Post3 (N : Nat) (Lf : Term → Prop) (f : Term → Term → Term → Except Exception Term) : Prop :=
  ∀ a b c v, f a b c = .ok v → HashD N Lf a → HashD N Lf b → HashD N Lf c → HashD N Lf v

def Post4 (N : Nat) (Lf : Term → Prop) (f : Term → Term → Term → Term → Except Exception Term) : Prop :=
  ∀ a b c d v, f a b c d = .ok v → HashD N Lf a → HashD N Lf b → HashD N Lf c → HashD N Lf d → HashD N Lf v

theorem RetD.post1 {N : Nat} {Lf : Term → Prop} {f : Term → Except Exception Term} (h : Post1 N Lf f) {a : Term}
    (ha : HashD N Lf a) : RetD N Lf (f a) := retD_iff.mpr fun v e => h a v e ha

theorem RetD.post3 {N : Nat} {Lf : Term → Prop} {f : Term → Term → Term → Except Exception Term} (h : Post3 N Lf f) {a b c : Term}
    (ha : HashD N Lf a) (hb : HashD N Lf b) (hc : HashD N Lf c) : RetD N Lf (f a b c) :=
  retD_iff.mpr fun v e => h a b c v e ha hb hc

theorem RetD.post4 {N : Nat} {Lf : Term → Prop} {f : Term → Term → Term → Term → Except Exception Term} (h : Post4 N Lf f)
    {a b c d : Term} (ha : HashD N Lf a) (hb : HashD N Lf b) (hc : HashD N Lf c) (hd : HashD N Lf d) : RetD N Lf (f a b c d) :=
  retD_iff.mpr fun v e => h a b c d v e ha hb hc hd

/-- From a postcondition on returns, as fixed-point induction gives it. -/
theorem RetD.of2 {N : Nat} {Lf : Term → Prop} {f : Term → Term → Except Exception Term}
    (h : ∀ a b v, f a b = .ok v → HashD N Lf a → HashD N Lf b → HashD N Lf v) {a b : Term} (ha : HashD N Lf a)
    (hb : HashD N Lf b) : RetD N Lf (f a b) := retD_iff.mpr fun v e => h a b v e ha hb

/-- Pushes `RetD` through a translated body: binds, guards, matches, returns. -/
macro "retd" : tactic => `(tactic| repeat' (first
  | with_reducible exact RetD.error
  | with_reducible exact RetD.lt | with_reducible exact RetD.gt | with_reducible exact RetD.eqv
  | with_reducible exact RetD.exact
  | (with_reducible apply RetD.andAlso)
  | (with_reducible apply RetD.orElse)
  | with_reducible exact RetD.same_lit
  | (with_reducible apply RetD.guard)
  | (with_reducible apply RetD.bind)
  | (intro _ _)
  | (with_reducible apply RetD.ok)
  | (with_reducible apply RetD.pure)
  | assumption
  | (exact .atom _) | (exact .integer _) | (exact .nil)
  | (rw [hashD_tuple3]; refine ⟨?_, ?_, ?_, fun _ h => by cases h⟩)
  | (rw [hashD_tuple5]; refine ⟨by omega, ?_, ?_, ?_, ?_⟩)
  | (with_reducible apply node_new_hashD (by assumption))
  | (with_reducible apply RetD.post2 (by assumption))
  | (with_reducible apply RetD.post1 (by assumption))
  | (with_reducible apply RetD.post3 (by assumption))
  | (with_reducible apply RetD.post4 (by assumption))
  | (with_reducible apply compare_hashD (by assumption))
  | (refine (?_ : HashD _ _ _); simp_all only [hashD_tuple, List.forall_mem_cons, List.forall_mem_nil, and_true]; done)
  | split))

theorem RetD.same_lit {N : Nat} {Lf : Term → Prop} {a b : Term} : RetD N Lf (Elixir.Module.Types.Descr.«same_lit?/2» a b) := by
  unfold Elixir.Module.Types.Descr.«same_lit?/2»
  dsimp only
  retd

theorem compare_hashD {N : Nat} {Lf : Term → Prop} (hN : 2 ^ 32 ≤ N) {a b : Term} (ha : HashD N Lf a) (hb : HashD N Lf b) :
    RetD N Lf (Elixir.Module.Types.Descr.«bdd_compare/2» a b) := by
  unfold Elixir.Module.Types.Descr.«bdd_compare/2»
  retd


/-- Fixed-point induction for `Post2` over a mutual block of four functions of two arguments. -/
macro "post2_block" N:term "," Lf:term "," ind:term : tactic => `(tactic| (
  refine $ind (Post2 $N $Lf) (Post2 $N $Lf) (Post2 $N $Lf) (Post2 $N $Lf)
    (Lynx.Except.admissible_returns2 (fun a b v => HashD $N $Lf a → HashD $N $Lf b → HashD $N $Lf v))
    (Lynx.Except.admissible_returns2 (fun a b v => HashD $N $Lf a → HashD $N $Lf b → HashD $N $Lf v))
    (Lynx.Except.admissible_returns2 (fun a b v => HashD $N $Lf a → HashD $N $Lf b → HashD $N $Lf v))
    (Lynx.Except.admissible_returns2 (fun a b v => HashD $N $Lf a → HashD $N $Lf b → HashD $N $Lf v)) ?_ ?_ ?_ ?_
  all_goals
    intros
    intro a b v run ha hb
    refine retD_iff.mp ?_ v run
    clear run
    dsimp only
    retd))

set_option maxHeartbeats 4000000 in
theorem union_hashD {N : Nat} {Lf : Term → Prop} (hN : 2 ^ 32 ≤ N) :
    Post2 N Lf Elixir.Module.Types.Descr.«bdd_union/2» ∧ Post2 N Lf Elixir.Module.Types.Descr.«bdd_remove/2» ∧
      Post2 N Lf Elixir.Module.Types.Descr.«bdd_remove_leaf/2» ∧ Post2 N Lf Elixir.Module.Types.Descr.«bdd_remove_bdd/2» := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · post2_block N, Lf, Elixir.Module.Types.Descr.«bdd_union/2».fixpoint_induct
    all_goals first | (apply compare_hashD (Lf := Lf) hN <;> assumption) | exact RetD.same_lit
  · post2_block N, Lf, Elixir.Module.Types.Descr.«bdd_remove/2».fixpoint_induct
    all_goals first | (apply compare_hashD (Lf := Lf) hN <;> assumption) | exact RetD.same_lit
  · post2_block N, Lf, Elixir.Module.Types.Descr.«bdd_remove_leaf/2».fixpoint_induct
    all_goals first | (apply compare_hashD (Lf := Lf) hN <;> assumption) | exact RetD.same_lit
  · post2_block N, Lf, Elixir.Module.Types.Descr.«bdd_remove_bdd/2».fixpoint_induct
    all_goals first | (apply compare_hashD (Lf := Lf) hN <;> assumption) | exact RetD.same_lit

/-- Steps of fixed-point induction for `PostK`: the body keeps node hashes, given the recursive calls do. -/
macro "post_step" : tactic => `(tactic| (
  intros
  first
    | intro a b c d v run ha hb hc hd
    | intro a b c v run ha hb hc
    | intro a b v run ha hb
    | intro a v run ha
  refine retD_iff.mp ?_ _ run
  clear run
  dsimp only
  retd))

set_option maxHeartbeats 4000000 in
theorem inter_hashD {N : Nat} {Lf : Term → Prop} (hN : 2 ^ 32 ≤ N) :
    Post2 N Lf Elixir.Module.Types.Descr.«bdd_intersection/2» ∧ Post4 N Lf Elixir.Module.Types.Descr.«bdd_intersection_eq/4» := by
  have hu := (union_hashD (Lf := Lf) hN).1
  have adm2 := Lynx.Except.admissible_returns2 (fun a b v => HashD N Lf a → HashD N Lf b → HashD N Lf v)
  have adm4 := Lynx.Except.admissible_returns4
    (fun a b c d v => HashD N Lf a → HashD N Lf b → HashD N Lf c → HashD N Lf d → HashD N Lf v)
  refine ⟨?_, ?_⟩
  · refine Elixir.Module.Types.Descr.«bdd_intersection/2».fixpoint_induct (Post2 N Lf) (Post4 N Lf) adm2 adm4 ?_ ?_
    all_goals post_step
    all_goals first | (apply compare_hashD (Lf := Lf) hN <;> assumption) | exact RetD.same_lit
  · refine Elixir.Module.Types.Descr.«bdd_intersection_eq/4».fixpoint_induct (Post2 N Lf) (Post4 N Lf) adm2 adm4 ?_ ?_
    all_goals post_step
    all_goals first | (apply compare_hashD (Lf := Lf) hN <;> assumption) | exact RetD.same_lit

theorem neg_hashD {N : Nat} {Lf : Term → Prop} (hN : 2 ^ 32 ≤ N) : Post1 N Lf Elixir.Module.Types.Descr.«bdd_negation/1» := by
  have hi := (inter_hashD (Lf := Lf) hN).1
  have hu := (union_hashD (Lf := Lf) hN).1
  suffices all : ∀ n a, sizeOf a ≤ n → HashD N Lf a → RetD N Lf (Elixir.Module.Types.Descr.«bdd_negation/1» a) from
    fun a v run ha => retD_iff.mp (all _ a (Nat.le_refl _) ha) v run
  intro n
  induction n with
  | zero => intro a h; exact absurd h (by cases a <;> simp)
  | succ n ih =>
    intro a le ha
    rw [Elixir.Module.Types.Descr.«bdd_negation/1».eq_def]
    split
    · exact RetD.pure (.atom _)
    · exact RetD.pure (.atom _)
    · exact node_new_hashD (Lf := Lf) hN ha (.atom _) (.atom _) (.atom _)
    · rename_i h lit c u d
      have ch : sizeOf c < sizeOf (Term.tuple ⟨[h, lit, c, u, d]⟩) ∧ sizeOf u < sizeOf (Term.tuple ⟨[h, lit, c, u, d]⟩) ∧
          sizeOf d < sizeOf (Term.tuple ⟨[h, lit, c, u, d]⟩) := sizeOf_children h lit c u d
      have mem := (hashD_tuple.mp ha).1
      have hl := mem lit (by simp)
      have hc := mem c (by simp)
      have hu' := mem u (by simp)
      have hd := mem d (by simp)
      have rc := ih c (by omega) hc
      have rd := ih d (by omega) hd
      have ru := ih u (by omega) hu'
      retd
    · exact RetD.error

theorem neg_union_hashD {N : Nat} {Lf : Term → Prop} (hN : 2 ^ 32 ≤ N) : Post2 N Lf Elixir.Module.Types.Descr.«bdd_negation_union/2» := by
  have hi := (inter_hashD (Lf := Lf) hN).1
  have hn := neg_hashD (Lf := Lf) hN
  intro a b v run ha hb
  refine retD_iff.mp ?_ v run
  unfold Elixir.Module.Types.Descr.«bdd_negation_union/2»
  retd

set_option maxHeartbeats 4000000 in
theorem diff_hashD {N : Nat} {Lf : Term → Prop} (hN : 2 ^ 32 ≤ N) :
    Post2 N Lf Elixir.Module.Types.Descr.«bdd_difference/2» ∧ Post3 N Lf Elixir.Module.Types.Descr.«bdd_difference_union/3» := by
  have hu := (union_hashD (Lf := Lf) hN).1
  have hi := (inter_hashD (Lf := Lf) hN).1
  have adm2 := Lynx.Except.admissible_returns2 (fun a b v => HashD N Lf a → HashD N Lf b → HashD N Lf v)
  have adm3 := Lynx.Except.admissible_returns3 (fun a b c v => HashD N Lf a → HashD N Lf b → HashD N Lf c → HashD N Lf v)
  have hn := neg_hashD (Lf := Lf) hN
  have hnu := neg_union_hashD (Lf := Lf) hN
  refine ⟨?_, ?_⟩
  · refine Elixir.Module.Types.Descr.«bdd_difference/2».fixpoint_induct (Post2 N Lf) (Post3 N Lf) adm2 adm3 ?_ ?_
    all_goals post_step
    all_goals first | (apply compare_hashD (Lf := Lf) hN <;> assumption) | exact RetD.same_lit
  · refine Elixir.Module.Types.Descr.«bdd_difference_union/3».fixpoint_induct (Post2 N Lf) (Post3 N Lf) adm2 adm3 ?_ ?_
    all_goals post_step
    all_goals first | (apply compare_hashD (Lf := Lf) hN <;> assumption) | exact RetD.same_lit

/-! Library functions keep node hashes: their results are built from the entries of their arguments and from what
their callbacks return. -/

/-- Map keys that are integers lie in `(-N, N)`. -/
def KeyB (N : Nat) (k : Term) : Prop := ∀ i : Int, k = .integer i → i.natAbs < N

@[simp] theorem keyB_atom {N : Nat} {s : String} : KeyB N (.atom s) := fun _ h => by cases h

/-- Entries whose keys and values keep node hashes. -/
def HashDE (N : Nat) (Lf : Term → Prop) (es : List (Term × Term)) : Prop :=
  ∀ e ∈ es, HashD N Lf e.1 ∧ HashD N Lf e.2 ∧ KeyB N e.1

theorem hashD_map {N : Nat} {Lf : Term → Prop} {es : List (Term × Term)} : HashD N Lf (.map es) ↔ HashDE N Lf es := by
  constructor
  · intro h; cases h; rename_i h₁ h₂ h₃; exact fun e me => ⟨h₁ e me, h₂ e me, h₃ e me⟩
  · intro h; exact .map es (fun e me => (h e me).1) (fun e me => (h e me).2.1) (fun e me => (h e me).2.2)

theorem HashDE.cons {N : Nat} {Lf : Term → Prop} {e : Term × Term} {es : List (Term × Term)} (he : HashD N Lf e.1 ∧ HashD N Lf e.2 ∧ KeyB N e.1)
    (hs : HashDE N Lf es) : HashDE N Lf (e :: es) := by
  intro x mx
  rcases List.mem_cons.mp mx with rfl | mx
  · exact he
  · exact hs x mx

theorem HashDE.tail {N : Nat} {Lf : Term → Prop} {e : Term × Term} {es : List (Term × Term)} (h : HashDE N Lf (e :: es)) :
    HashDE N Lf es := fun x mx => h x (List.mem_cons_of_mem _ mx)

theorem HashDE.sub {N : Nat} {Lf : Term → Prop} {es es' : List (Term × Term)} (h : HashDE N Lf es) (sub : ∀ e ∈ es', e ∈ es) :
    HashDE N Lf es' := fun e me => h e (sub e me)

theorem hashDE_mapPut {N : Nat} {Lf : Term → Prop} {k v : Term} (hk : HashD N Lf k) (hv : HashD N Lf v) (kb : KeyB N k) :
    ∀ es : List (Term × Term), HashDE N Lf es → HashDE N Lf (Term.mapPut k v es)
  | [], _ => by
    intro x mx
    simp only [Term.mapPut, List.mem_cons, List.mem_nil_iff, or_false] at mx
    subst mx; exact ⟨hk, hv, kb⟩
  | e :: rest, h => by
    unfold Term.mapPut
    split
    · exact HashDE.cons ⟨(h e List.mem_cons_self).1, hv, (h e List.mem_cons_self).2.2⟩ h.tail
    · exact HashDE.cons (h e List.mem_cons_self) (hashDE_mapPut hk hv kb rest h.tail)

/-- Putting a key a map holds keeps its key. -/
theorem hashDE_mapPut_present {N : Nat} {Lf : Term → Prop} {k v : Term} (hv : HashD N Lf v) :
    ∀ es : List (Term × Term), (es.find? fun e => Term.equalExact (Term.fuel k e.1) k e.1).isSome →
      HashDE N Lf es → HashDE N Lf (Term.mapPut k v es)
  | [], hf, _ => by simp at hf
  | e :: rest, hf, h => by
    unfold Term.mapPut
    split
    · exact HashDE.cons ⟨(h e List.mem_cons_self).1, hv, (h e List.mem_cons_self).2.2⟩ h.tail
    · rename_i ne
      simp only [List.find?_cons] at hf
      have ne' : Term.equalExact (Term.fuel k e.1) k e.1 = Bool.false := by simpa using ne
      rw [ne'] at hf
      exact HashDE.cons (h e List.mem_cons_self) (hashDE_mapPut_present hv rest hf h.tail)

theorem hashDE_mapPutAll {N : Nat} {Lf : Term → Prop} : ∀ (ps es : List (Term × Term)), HashDE N Lf es → HashDE N Lf ps →
    HashDE N Lf (Term.mapPutAll es ps)
  | [], es, he, _ => by simpa [Term.mapPutAll] using he
  | p :: ps, es, he, hp => by
    have := hashDE_mapPutAll ps (Term.mapPut p.1 p.2 es)
      (hashDE_mapPut (hp p List.mem_cons_self).1 (hp p List.mem_cons_self).2.1 (hp p List.mem_cons_self).2.2 es he) hp.tail
    simpa [Term.mapPutAll] using this

theorem hashDE_mapEntries {N : Nat} {Lf : Term → Prop} {es : List (Term × Term)} (h : HashDE N Lf es) : HashDE N Lf (Term.mapEntries es) :=
  h.sub fun _ me => Term.mem_of_mem_mapEntries me

theorem hashDE_reverse {N : Nat} {Lf : Term → Prop} {es : List (Term × Term)} (h : HashDE N Lf es) : HashDE N Lf es.reverse :=
  h.sub fun _ me => List.mem_reverse.mp me

theorem hashD_lookup {N : Nat} {Lf : Term → Prop} {es : List (Term × Term)} {k v : Term} (h : HashDE N Lf es)
    (hl : (es.find? fun e => Term.equalExact (Term.fuel k e.1) k e.1).map Prod.snd = some v) : HashD N Lf v := by
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hl
  exact (h e (List.mem_of_find?_eq_some he)).2.1

theorem hashD_mapLookup {N : Nat} {Lf : Term → Prop} {es : List (Term × Term)} {k v : Term} (h : HashDE N Lf es)
    (hl : Term.mapLookup es k = some v) : HashD N Lf v := hashD_lookup h hl

/-- Lists all of whose elements keep node hashes. -/
theorem mapM_all {α β : Type} {ε : Type} {f : α → Except ε β} (P : α → Prop) (Q : β → Prop)
    (hf : ∀ x, P x → ∀ y, f x = .ok y → Q y) :
    ∀ (xs : List α) (ys : List β), (∀ x ∈ xs, P x) → xs.mapM f = .ok ys → ∀ y ∈ ys, Q y
  | [], ys, _, h => by simp [List.mapM_nil, pure, Except.pure] at h; subst h; simp
  | x :: xs, ys, hx, h => by
    rw [List.mapM_cons] at h
    cases fx : f x with
    | error e => rw [fx] at h; cases h
    | ok y =>
      rw [fx] at h
      simp only [bind, Except.bind] at h
      cases fxs : xs.mapM f with
      | error e => rw [fxs] at h; cases h
      | ok ys' =>
        rw [fxs] at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        intro z mz
        rcases List.mem_cons.mp mz with rfl | mz
        · exact hf x (hx x List.mem_cons_self) _ fx
        · exact mapM_all P Q hf xs ys' (fun x' m => hx x' (List.mem_cons_of_mem _ m)) fxs z mz

theorem RetD.mput {N : Nat} {Lf : Term → Prop} {k v m : Term} (hk : HashD N Lf k) (hv : HashD N Lf v) (kb : KeyB N k)
    (hm : HashD N Lf m) :
    RetD N Lf (Erlang.maps.«put/3» k v m) := by
  rw [retD_iff]; intro r e
  unfold Erlang.maps.«put/3» at e
  split at e
  · cases e; exact hashD_map.mpr (hashDE_mapPut hk hv kb _ (hashD_map.mp hm))
  · cases e

theorem RetD.mremove {N : Nat} {Lf : Term → Prop} {k m : Term} (hm : HashD N Lf m) : RetD N Lf (Erlang.maps.«remove/2» k m) := by
  rw [retD_iff]; intro r e
  unfold Erlang.maps.«remove/2» at e
  split at e
  · cases e; exact hashD_map.mpr ((hashD_map.mp hm).sub fun _ me => (List.mem_filter.mp me).1)
  · cases e

theorem RetD.mget {N : Nat} {Lf : Term → Prop} {k m : Term} (hm : HashD N Lf m) : RetD N Lf (Erlang.maps.«get/2» k m) := by
  rw [retD_iff]; intro r e
  unfold Erlang.maps.«get/2» at e
  split at e
  · split at e
    · cases e; exact hashD_lookup (hashD_map.mp hm) ‹_›
    · cases e
  · cases e

theorem RetD.mergeWith {N : Nat} {Lf : Term → Prop} {d : Dispatcher} {f l r : Term}
    (hc : ∀ a b c, HashD N Lf a → HashD N Lf b → HashD N Lf c → RetD N Lf (d.pure f #[a, b, c])) (hl : HashD N Lf l)
    (hr : HashD N Lf r) : RetD N Lf (Erlang.maps.«merge_with/3» d f l r : Except Exception Term) := by
  rw [retD_iff]; intro res e
  unfold Erlang.maps.«merge_with/3» at e
  split at e
  · rename_i l' r'
    have hl' := hashD_map.mp hl
    have hr' := hashD_map.mp hr
    obtain ⟨ys, mm, e⟩ := bind_ok_inv e
    cases e
    have all := mapM_all (fun (p : Term × Term) => HashD N Lf p.1 ∧ HashD N Lf p.2 ∧ KeyB N p.1)
      (fun (p : Term × Term) => HashD N Lf p.1 ∧ HashD N Lf p.2 ∧ KeyB N p.1)
      (fun x hx y fy => by
        split at fy
        · rename_i value hv
          obtain ⟨w, dc, fy⟩ := bind_ok_inv (show _ >>= _ = _ from fy)
          cases fy
          exact ⟨hx.1, retD_iff.mp (hc _ _ _ hx.1 (hashD_mapLookup hl' hv) hx.2.1) w dc, hx.2.2⟩
        · cases fy; exact hx)
      _ ys (hashDE_mapEntries hr') mm
    exact hashD_map.mpr (hashDE_mapPutAll _ _ hl' (hashDE_reverse all))
  all_goals cases e

theorem RetD.intersectWith {N : Nat} {Lf : Term → Prop} {d : Dispatcher} {f l r : Term}
    (hc : ∀ a b c, HashD N Lf a → HashD N Lf b → HashD N Lf c → RetD N Lf (d.pure f #[a, b, c])) (hl : HashD N Lf l)
    (hr : HashD N Lf r) : RetD N Lf (Erlang.maps.«intersect_with/3» d f l r : Except Exception Term) := by
  rw [retD_iff]; intro res e
  unfold Erlang.maps.«intersect_with/3» at e
  split at e
  · rename_i l' r'
    have hl' := hashD_map.mp hl
    have hr' := hashD_map.mp hr
    obtain ⟨ys, mm, e⟩ := bind_ok_inv e
    cases e
    have all := mapM_all (fun (p : Term × Term) => HashD N Lf p.1 ∧ HashD N Lf p.2 ∧ KeyB N p.1)
      (fun (o : Option (Term × Term)) => ∀ p, o = some p → HashD N Lf p.1 ∧ HashD N Lf p.2 ∧ KeyB N p.1)
      (fun x hx y fy => by
        split at fy
        · rename_i value hv
          obtain ⟨w, dc, fy⟩ := bind_ok_inv (show _ >>= _ = _ from fy)
          cases fy
          intro e he; cases he
          exact ⟨hx.1, retD_iff.mp (hc _ _ _ hx.1 hx.2.1 (hashD_mapLookup hr' hv)) w dc, hx.2.2⟩
        · cases fy; intro e he; cases he)
      _ ys (hashDE_mapEntries hl') mm
    refine hashD_map.mpr fun e me => ?_
    obtain ⟨o, mo, eo⟩ := List.mem_filterMap.mp (show e ∈ ys.filterMap id from me)
    exact all o mo e eo
  all_goals cases e

theorem elements_hashDE {N : Nat} {Lf : Term → Prop} {a : Term} (ha : HashD N Lf a) :
    ∀ l, Lynx.Sets.elements? a = some l → HashDE N Lf l := by
  intro l hl
  unfold Lynx.Sets.elements? at hl
  split at hl
  · split at hl
    · cases hl; exact hashD_map.mp ha
    · cases hl
  · cases hl

theorem RetD.sunion {N : Nat} {Lf : Term → Prop} {a b : Term} (ha : HashD N Lf a) (hb : HashD N Lf b) :
    RetD N Lf (Erlang.sets.«union/2» a b) := by
  rw [retD_iff]; intro r e
  unfold Erlang.sets.«union/2» at e
  split at e
  · rename_i l r' hl hr
    cases e
    exact hashD_map.mpr (hashDE_mapPutAll _ _ (elements_hashDE ha l hl) (hashDE_reverse (elements_hashDE hb r' hr)))
  · cases e

theorem RetD.sfilter {N : Nat} {Lf : Term → Prop} {a : Term} {keep : Term × Term → Bool} (ha : HashD N Lf a)
    (sh : ∀ l, Lynx.Sets.elements? a = some l → HashDE N Lf l) :
    ∀ l, Lynx.Sets.elements? a = some l →
      HashD N Lf (.map (((Term.mapEntries l).filter keep).map fun entry => (entry.1, Term.nil))) := by
  intro l hl
  refine hashD_map.mpr fun e me => ?_
  obtain ⟨e', me', rfl⟩ := List.mem_map.mp me
  have h := hashDE_mapEntries (sh l hl) e' ((List.mem_filter.mp me').1)
  exact ⟨h.1, .nil, h.2.2⟩

theorem RetD.sintersection {N : Nat} {Lf : Term → Prop} {a b : Term} (ha : HashD N Lf a) : RetD N Lf (Erlang.sets.«intersection/2» a b) := by
  rw [retD_iff]; intro r e
  unfold Erlang.sets.«intersection/2» at e
  split at e
  · rename_i l r' hl hr
    cases e
    exact RetD.sfilter ha (elements_hashDE ha) l hl
  · cases e

theorem RetD.ssubtract {N : Nat} {Lf : Term → Prop} {a b : Term} (ha : HashD N Lf a) : RetD N Lf (Erlang.sets.«subtract/2» a b) := by
  rw [retD_iff]; intro r e
  unfold Erlang.sets.«subtract/2» at e
  split at e
  · rename_i l r' hl hr
    cases e
    exact RetD.sfilter ha (elements_hashDE ha) l hl
  · cases e

theorem RetD.ssize {N : Nat} {Lf : Term → Prop} {a : Term} : RetD N Lf (Erlang.sets.«size/1» a) := by
  rw [retD_iff]; intro r e
  unfold Erlang.sets.«size/1» at e
  split at e
  · cases e; exact .integer _
  · cases e

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Node hashes stay bounded through the operations on types: the kind-level operations, and the cycle of `unfold/1`,
`expand_node/1`, `rec_eval/3` and the bare operations, by induction on the depth of the dispatcher and fixed-point
induction at each depth. -/

/-- Computations that return numbers. -/
theorem RetD.scalar {N : Nat} {Lf : Term → Prop} {e : Except Exception Term}
    (h : ∀ v, e = .ok v → (∃ i, v = .integer i) ∨ (∃ f, v = .float f)) : RetD N Lf e := by
  rw [retD_iff]; intro v e'
  rcases h v e' with ⟨i, rfl⟩ | ⟨f, rfl⟩
  · exact .integer i
  · exact .float f

theorem elim_float {e : Exception} {v : Term} : ∀ (o : Option FiniteFloat),
    o.elim (throw e : Except Exception Term) (fun value => Except.ok (Term.float value)) = Except.ok v →
      ∃ f, v = .float f
  | none, h => by cases h
  | some f, h => by cases h; exact ⟨f, rfl⟩

theorem RetD.minus {N : Nat} {Lf : Term → Prop} {a b : Term} : RetD N Lf (Erlang.erlang.«-/2» a b) := by
  refine RetD.scalar fun v h => ?_
  unfold Erlang.erlang.«-/2» at h
  split at h
  · cases h; exact Or.inl ⟨_, rfl⟩
  · exact Or.inr (elim_float _ h)
  · exact Or.inr (elim_float _ h)
  · exact Or.inr (elim_float _ h)
  · cases h

theorem hashD_tuple2 {N : Nat} {Lf : Term → Prop} {a b : Term} : HashD N Lf (.tuple #[a, b]) ↔ HashD N Lf a ∧ HashD N Lf b := by
  rw [show (#[a, b] : Array Term) = ⟨[a, b]⟩ from rfl, hashD_tuple]
  constructor
  · rintro ⟨all, -, -⟩; exact ⟨all _ (by simp), all _ (by simp)⟩
  · rintro ⟨ha, hb⟩
    refine ⟨fun x mx => ?_, fun h' a' b' c' d' e => by simp at e, fun k x y e => by simp at e⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at mx
    rcases mx with rfl | rfl <;> assumption

theorem RetD.plus {N : Nat} {Lf : Term → Prop} {a b : Term} : RetD N Lf (Erlang.erlang.«+/2» a b) := by
  refine RetD.scalar fun v h => ?_
  unfold Erlang.erlang.«+/2» at h
  split at h
  · cases h; exact Or.inl ⟨_, rfl⟩
  · exact Or.inr (elim_float _ h)
  · exact Or.inr (elim_float _ h)
  · exact Or.inr (elim_float _ h)
  · cases h

theorem RetD.bsl {N : Nat} {Lf : Term → Prop} {a b : Term} : RetD N Lf (Erlang.erlang.«bsl/2» a b) := by
  refine RetD.scalar fun v h => ?_
  unfold Erlang.erlang.«bsl/2» at h
  split at h <;> first | (cases h; done) | (cases h; exact Or.inl ⟨_, rfl⟩)

theorem RetD.min {N : Nat} {Lf : Term → Prop} {a b : Term} (ha : HashD N Lf a) (hb : HashD N Lf b) : RetD N Lf (Erlang.erlang.«min/2» a b) := by
  rw [retD_iff]; intro v h
  unfold Erlang.erlang.«min/2» at h
  cases h; split <;> assumption

theorem length_int {v : Term} : ∀ t, Erlang.erlang.«length/1» t = .ok v → ∃ i, v = .integer i
  | .nil, h => by cases h; exact ⟨0, rfl⟩
  | .cons _ tail, h => by
    unfold Erlang.erlang.«length/1» at h
    cases ht : Erlang.erlang.«length/1» tail with
    | error x => rw [ht] at h; cases h
    | ok w =>
      rw [ht] at h
      cases w <;> first | (cases h; done) | (cases h; exact ⟨_, rfl⟩)
  | .integer _, h | .float _, h | .atom _, h | .reference _, h | .function _ _ _ _ _, h | .pid _, h
  | .tuple _, h | .map _, h | .bitstring _ _ _, h => by unfold Erlang.erlang.«length/1» at h; cases h

theorem RetD.length {N : Nat} {Lf : Term → Prop} {a : Term} : RetD N Lf (Erlang.erlang.«length/1» a) :=
  RetD.scalar fun v h => Or.inl (length_int a h)

theorem RetD.is_list {N : Nat} {Lf : Term → Prop} {a : Term} : RetD N Lf (Erlang.erlang.«is_list/1» a) := by
  rw [retD_iff]; intro v h
  unfold Erlang.erlang.«is_list/1» at h
  split at h <;> (cases h; exact .atom _)

theorem RetD.map_size {N : Nat} {Lf : Term → Prop} {a : Term} : RetD N Lf (Erlang.erlang.«map_size/1» a) := by
  refine RetD.scalar fun v h => ?_
  unfold Erlang.erlang.«map_size/1» at h
  split at h <;> first | (cases h; done) | (cases h; exact Or.inl ⟨_, rfl⟩)

theorem RetD.phash2 {N : Nat} {Lf : Term → Prop} {a : Term} : RetD N Lf (Erlang.erlang.«phash2/1» a) :=
  RetD.scalar fun v h => by cases h; exact Or.inl ⟨_, rfl⟩

theorem RetD.band {N : Nat} {Lf : Term → Prop} {a b : Term} : RetD N Lf (Erlang.erlang.«band/2» a b) := by
  refine RetD.scalar fun v h => ?_
  unfold Erlang.erlang.«band/2» at h
  split at h <;> first | (cases h; done) | (cases h; exact Or.inl ⟨_, rfl⟩)

theorem RetD.bor {N : Nat} {Lf : Term → Prop} {a b : Term} : RetD N Lf (Erlang.erlang.«bor/2» a b) := by
  refine RetD.scalar fun v h => ?_
  unfold Erlang.erlang.«bor/2» at h
  split at h <;> first | (cases h; done) | (cases h; exact Or.inl ⟨_, rfl⟩)

/-- Computations of pairs whose components keep node hashes. -/
@[irreducible] def RetP (N : Nat) (Lf : Term → Prop) (e : Except Exception (Term × Term)) : Prop := ∀ v, e = .ok v → HashD N Lf v.1 ∧ HashD N Lf v.2

theorem retP_iff {N : Nat} {Lf : Term → Prop} {e : Except Exception (Term × Term)} :
    RetP N Lf e ↔ ∀ v, e = .ok v → HashD N Lf v.1 ∧ HashD N Lf v.2 := by unfold RetP; rfl

theorem RetD.bindP {N : Nat} {Lf : Term → Prop} {e : Except Exception (Term × Term)} {f : Term × Term → Except Exception Term}
    (he : RetP N Lf e) (hf : ∀ x y, HashD N Lf x → HashD N Lf y → RetD N Lf (f (x, y))) : RetD N Lf (e >>= f) := by
  rw [retD_iff]; rw [retP_iff] at he
  intro v h
  cases e with
  | error x => cases h
  | ok x => exact retD_iff.mp (hf x.1 x.2 (he x rfl).1 (he x rfl).2) v h

theorem RetP.bind {N : Nat} {Lf : Term → Prop} {e : Except Exception Term} {f : Term → Except Exception (Term × Term)}
    (he : RetD N Lf e) (hf : ∀ x, HashD N Lf x → RetP N Lf (f x)) : RetP N Lf (e >>= f) := by
  rw [retP_iff]; rw [retD_iff] at he
  intro v h
  cases e with
  | error x => cases h
  | ok x => exact retP_iff.mp (hf x (he x rfl)) v h

theorem RetP.pure {N : Nat} {Lf : Term → Prop} {a b : Term} (ha : HashD N Lf a) (hb : HashD N Lf b) : RetP N Lf (pure (a, b)) := by
  rw [retP_iff]; intro v h; cases h; exact ⟨ha, hb⟩

theorem RetP.error {N : Nat} {Lf : Term → Prop} {x : Exception} : RetP N Lf (.error x) := by
  rw [retP_iff]; intro v h; cases h


theorem RetD.mupdate {N : Nat} {Lf : Term → Prop} {k v m : Term} (hk : HashD N Lf k) (hv : HashD N Lf v) (hm : HashD N Lf m) :
    RetD N Lf (Erlang.maps.«update/3» k v m) := by
  rw [retD_iff]; intro r e
  unfold Erlang.maps.«update/3» at e
  split at e
  · split at e
    · rename_i hf; cases e; exact hashD_map.mpr (hashDE_mapPut_present hv _ hf (hashD_map.mp hm))
    · cases e
  · cases e

theorem optionMapM_mem {α β : Type} {f : α → Option β} :
    ∀ (xs : List α) (ys : List β), xs.mapM f = some ys → ∀ y ∈ ys, ∃ x ∈ xs, f x = some y
  | [], ys, h => by simp [List.mapM_nil, pure] at h; subst h; simp
  | x :: xs, ys, h => by
    rw [List.mapM_cons] at h
    cases fx : f x with
    | none => rw [fx] at h; cases h
    | some y =>
      rw [fx] at h
      cases fxs : xs.mapM f with
      | none => rw [fxs] at h; cases h
      | some ys' =>
        rw [fxs] at h
        simp only [bind, Option.bind, pure, Option.some.injEq] at h
        subst h
        intro z mz
        rcases List.mem_cons.mp mz with rfl | mz
        · exact ⟨x, List.mem_cons_self, fx⟩
        · obtain ⟨x', mx', e⟩ := optionMapM_mem xs ys' fxs z mz
          exact ⟨x', List.mem_cons_of_mem _ mx', e⟩

theorem hashD_getMapKeys {N : Nat} {Lf : Term → Prop} {ks : List Term} {m : Term} (hm : HashD N Lf m) :
    ∀ x ∈ Term.getMapKeys ks m, HashD N Lf x := by
  intro x mx
  unfold Term.getMapKeys at mx
  split at mx
  · rename_i es
    have he := hashD_map.mp hm
    cases hk : ks.mapM (fun key => (es.find? fun entry => Term.equalExact (Term.fuel key entry.1) key entry.1).map Prod.snd) with
    | none => rw [hk] at mx; simp at mx
    | some l =>
      rw [hk] at mx
      simp only [Option.getD_some] at mx
      obtain ⟨k, -, hkx⟩ := optionMapM_mem ks l hk x mx
      exact hashD_lookup he hkx
  · simp at mx

/-- Entries whose keys and values keep node hashes, with keys of any size. -/
def HashDP (N : Nat) (Lf : Term → Prop) (es : List (Term × Term)) : Prop := ∀ e ∈ es, HashD N Lf e.1 ∧ HashD N Lf e.2

theorem HashDE.pairs {N : Nat} {Lf : Term → Prop} {es : List (Term × Term)} (h : HashDE N Lf es) : HashDP N Lf es :=
  fun e me => ⟨(h e me).1, (h e me).2.1⟩

theorem pairList_hashDE {N : Nat} {Lf : Term → Prop} : ∀ t : Term, HashD N Lf t → ∀ ps, Term.pairList? t = some ps → HashDP N Lf ps
  | .nil, _, ps, h => by simp [Term.pairList?] at h; subst h; intro e me; simp at me
  | .cons (.tuple ⟨[k, v]⟩) tail, ht, ps, h => by
    cases ht with
    | cons _ _ hh htl =>
      simp only [Term.pairList?] at h
      cases hp : Term.pairList? tail with
      | none => rw [hp] at h; cases h
      | some ps' =>
        rw [hp] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        intro e me
        rcases List.mem_cons.mp me with rfl | me
        · exact hashD_tuple2.mp hh
        · exact pairList_hashDE tail htl ps' hp e me
  | .cons (.tuple ⟨[]⟩) _, _, _, h | .cons (.tuple ⟨[_]⟩) _, _, _, h
  | .cons (.tuple ⟨_ :: _ :: _ :: _⟩) _, _, _, h => by simp [Term.pairList?] at h
  | .cons (.integer _) _, _, _, h | .cons (.float _) _, _, _, h | .cons (.atom _) _, _, _, h
  | .cons (.reference _) _, _, _, h | .cons (.function _ _ _ _ _) _, _, _, h | .cons (.pid _) _, _, _, h
  | .cons (.map _) _, _, _, h | .cons .nil _, _, _, h | .cons (.cons _ _) _, _, _, h
  | .cons (.bitstring _ _ _) _, _, _, h => by simp [Term.pairList?] at h
  | .integer _, _, _, h | .float _, _, _, h | .atom _, _, _, h | .reference _, _, _, h
  | .function _ _ _ _ _, _, _, h | .pid _, _, _, h | .tuple _, _, _, h | .map _, _, _, h
  | .bitstring _ _ _, _, _, h => by simp [Term.pairList?] at h

theorem RetD.mfold {N : Nat} {Lf : Term → Prop} {d : Dispatcher} {f init m : Term}
    (hc : ∀ a b c, HashD N Lf a → HashD N Lf b → HashD N Lf c → RetD N Lf (d.pure f #[a, b, c])) (hi : HashD N Lf init)
    (hm : HashD N Lf m) : RetD N Lf (Erlang.maps.«fold/3» d f init m : Except Exception Term) := by
  have fold : ∀ (ps : List (Term × Term)) (acc : Term), HashDP N Lf ps → HashD N Lf acc →
      RetD N Lf (ps.foldlM (fun acc entry => (Dispatch.dispatch d f #[entry.1, entry.2, acc] : Except Exception Term)) acc) := by
    intro ps
    induction ps with
    | nil => intro acc _ ha; simpa using RetD.pure ha
    | cons p ps ih =>
      intro acc hp ha
      simp only [List.foldlM_cons]
      exact RetD.bind (hc _ _ _ (hp p List.mem_cons_self).1 (hp p List.mem_cons_self).2 ha)
        fun x hx => ih x (fun e me => hp e (List.mem_cons_of_mem _ me)) hx
  unfold Erlang.maps.«fold/3»
  split
  · split
    · exact fold _ _ (hashDE_mapEntries (hashD_map.mp ‹_›)).pairs hi
    · exact RetD.pure hi
    · rename_i k v rest
      have h3 := hashD_tuple3.mp ‹HashD N Lf (.tuple #[k, v, rest])›
      split
      · rename_i ps hps
        exact fold _ _ (fun e me => by
          rcases List.mem_cons.mp me with rfl | me
          · exact ⟨h3.1, h3.2.1⟩
          · exact pairList_hashDE rest h3.2.2.1 ps hps e me) hi
      · exact RetD.error
    · split
      · rename_i ps hps
        exact fold _ _ (pairList_hashDE _ hm ps hps) hi
      · exact RetD.error
  · exact RetD.error


theorem filter_kept {N : Nat} {Lf : Term → Prop} {d : Dispatcher} {p : Term} :
    ∀ (ps : List (Term × Term)) (ks : List (Term × Term)), HashDE N Lf ps →
      (do
        let kept ← ps.mapM fun entry => do
          match ← (Dispatch.dispatch d p #[entry.1, entry.2] : Except Exception Term) with
          | .atom "true" => pure (some entry)
          | .atom "false" => pure none
          | other => throw (Exception.error (.tuple #[.atom "case_clause", other]))
        pure kept.reduceOption : Except Exception (List (Term × Term))) = .ok ks → HashDE N Lf ks := by
  intro ps ks hp h
  obtain ⟨ys, mm, e⟩ := bind_ok_inv h
  cases e
  have all := mapM_all (fun (q : Term × Term) => HashD N Lf q.1 ∧ HashD N Lf q.2 ∧ KeyB N q.1)
    (fun (o : Option (Term × Term)) => ∀ q, o = some q → HashD N Lf q.1 ∧ HashD N Lf q.2 ∧ KeyB N q.1)
    (fun x hx y fy => by
      obtain ⟨w, -, fy⟩ := bind_ok_inv fy
      split at fy
      · cases fy; intro q hq; cases hq; exact hx
      · cases fy; intro q hq; cases hq
      · cases fy)
    _ ys hp mm
  intro q mq
  obtain ⟨o, mo, eo⟩ := List.mem_filterMap.mp (show q ∈ ys.filterMap id from mq)
  exact all o mo q eo

theorem RetD.mfilter {N : Nat} {Lf : Term → Prop} {d : Dispatcher} {p : Term} {es : List (Term × Term)}
    (hm : HashD N Lf (.map es)) : RetD N Lf (Erlang.maps.«filter/2» d p (.map es) : Except Exception Term) := by
  rw [retD_iff]; intro r e
  unfold Erlang.maps.«filter/2» at e
  split at e
  · dsimp only at e
    obtain ⟨ks, hk, e⟩ := bind_ok_inv e
    cases e
    exact hashD_map.mpr (filter_kept _ ks (hashDE_mapEntries (hashD_map.mp hm)) hk)
  · cases e

theorem intersectWith_map {d : Dispatcher} {f l r x : Term}
    (e : (Erlang.maps.«intersect_with/3» d f l r : Except Exception Term) = .ok x) : ∃ es, x = .map es := by
  unfold Erlang.maps.«intersect_with/3» at e
  split at e
  · obtain ⟨ys, -, e⟩ := bind_ok_inv e
    cases e; exact ⟨_, rfl⟩
  all_goals cases e

/-- Intersections of maps filtered afterwards, as `symmetrical_intersection/3` computes them. -/
theorem RetD.interFilter {N : Nat} {Lf : Term → Prop} {d d' : Dispatcher} {f l r p : Term}
    (hc : ∀ a b c, HashD N Lf a → HashD N Lf b → HashD N Lf c → RetD N Lf (d.pure f #[a, b, c])) (hl : HashD N Lf l)
    (hr : HashD N Lf r) :
    RetD N Lf ((Erlang.maps.«intersect_with/3» d f l r : Except Exception Term) >>= fun x =>
      (Erlang.maps.«filter/2» d' p x : Except Exception Term)) := by
  rw [retD_iff]
  intro w hw
  obtain ⟨x, hx, hw⟩ := bind_ok_inv hw
  obtain ⟨es, rfl⟩ := intersectWith_map hx
  exact retD_iff.mp (RetD.mfilter (retD_iff.mp (RetD.intersectWith hc hl hr) _ hx)) w hw

theorem hashD_isMember {N : Nat} {Lf : Term → Prop} {x : Term} : ∀ l : List Term, HashD N Lf (Term.isMember x l)
  | [] => .atom _
  | c :: rest => by unfold Term.isMember; split; exact .atom _; exact hashD_isMember rest

theorem hashD_of_getMapKeys_eq {N : Nat} {Lf : Term → Prop} {ks : List Term} {m : Term} {l : List Term} {x : Term}
    (h : Term.getMapKeys ks m = l) (hm : HashD N Lf m) (mx : x ∈ l) : HashD N Lf x :=
  hashD_getMapKeys hm x (h ▸ mx)


theorem table_sorted : Lynx.Dispatcher.sorted Erlang.program.fun_table = Bool.true := by decide +kernel

theorem entry_bare_union :
    Lynx.Dispatcher.find Erlang.program.fun_table "Elixir.Module.Types.Descr" "bare_union" 3 =
      some
        (Lynx.Term.FunEntry.apply fun lynxDispatch => fun captures args =>
          match (captures).toList, (args).toList with
          | [], [varg1, varg2, varg3] =>
            Elixir.Module.Types.Descr.«bare_union/3» lynxDispatch varg1 varg2 varg3
          | _, _ => Except.error (Lynx.Exception.error (Lynx.Term.atom "badarg"))) :=
  Lynx.Dispatcher.find_of_sorted (index := 169) table_sorted rfl

theorem RetD.bare_union_zero {N : Nat} {Lf : Term → Prop} {ext : Bool} {a b c : Term} :
    RetD N Lf ((D 0).pure (.function ext "Elixir.Module.Types.Descr" "bare_union" 3 #[]) #[a, b, c]) := by
  rw [Lynx.Dispatcher.pure_apply_zero entry_bare_union rfl]; exact RetD.error

theorem entry_bare_intersection :
    Lynx.Dispatcher.find Erlang.program.fun_table "Elixir.Module.Types.Descr" "bare_intersection" 3 =
      some
        (Lynx.Term.FunEntry.apply fun lynxDispatch => fun captures args =>
          match (captures).toList, (args).toList with
          | [], [varg1, varg2, varg3] =>
            Elixir.Module.Types.Descr.«bare_intersection/3» lynxDispatch varg1 varg2 varg3
          | _, _ => Except.error (Lynx.Exception.error (Lynx.Term.atom "badarg"))) :=
  Lynx.Dispatcher.find_of_sorted (index := 168) table_sorted rfl

theorem RetD.bare_intersection_zero {N : Nat} {Lf : Term → Prop} {ext : Bool} {a b c : Term} :
    RetD N Lf ((D 0).pure (.function ext "Elixir.Module.Types.Descr" "bare_intersection" 3 #[]) #[a, b, c]) := by
  rw [Lynx.Dispatcher.pure_apply_zero entry_bare_intersection rfl]; exact RetD.error

theorem entry_bare_difference :
    Lynx.Dispatcher.find Erlang.program.fun_table "Elixir.Module.Types.Descr" "bare_difference" 3 =
      some
        (Lynx.Term.FunEntry.apply fun lynxDispatch => fun captures args =>
          match (captures).toList, (args).toList with
          | [], [varg1, varg2, varg3] =>
            Elixir.Module.Types.Descr.«bare_difference/3» lynxDispatch varg1 varg2 varg3
          | _, _ => Except.error (Lynx.Exception.error (Lynx.Term.atom "badarg"))) :=
  Lynx.Dispatcher.find_of_sorted (index := 167) table_sorted rfl

theorem RetD.bare_difference_zero {N : Nat} {Lf : Term → Prop} {ext : Bool} {a b c : Term} :
    RetD N Lf ((D 0).pure (.function ext "Elixir.Module.Types.Descr" "bare_difference" 3 #[]) #[a, b, c]) := by
  rw [Lynx.Dispatcher.pure_apply_zero entry_bare_difference rfl]; exact RetD.error

theorem entry_dyndiff :
    Lynx.Dispatcher.find Erlang.program.fun_table "Elixir.Module.Types.Descr" "-dynamic_difference/3-fun-0-" 3 =
      some
        (Lynx.Term.FunEntry.apply fun lynxDispatch => fun captures args =>
          match (captures).toList, (args).toList with
          | [vcap1], [varg1, varg2, varg3] =>
            Elixir.Module.Types.Descr.«-dynamic_difference/3-fun-0-/4» lynxDispatch vcap1 varg1
              varg2 varg3
          | _, _ => Except.error (Lynx.Exception.error (Lynx.Term.atom "badarg"))) :=
  Lynx.Dispatcher.find_of_sorted (index := 147) table_sorted rfl

theorem RetD.bind_pure {N : Nat} {Lf : Term → Prop} {v : Term} {f : Term → Except Exception Term} (h : RetD N Lf (f v)) :
    RetD N Lf (Pure.pure v >>= f) := by simpa using h

/-- Pushes `RetD` through bodies, with the lemmas on types and library functions. -/
macro "retd2" : tactic => `(tactic| repeat' (first
  | with_reducible exact RetD.error
  | with_reducible exact RetD.lt | with_reducible exact RetD.gt | with_reducible exact RetD.eqv
  | with_reducible exact RetD.exact | with_reducible exact RetD.minus | with_reducible exact RetD.band
  | with_reducible exact RetD.bor | with_reducible exact RetD.ssize | with_reducible exact RetD.plus
  | with_reducible exact RetD.bsl | with_reducible exact RetD.length | with_reducible exact RetD.is_list
  | with_reducible exact RetD.phash2 | with_reducible exact RetD.map_size
  | (with_reducible apply RetD.min)
  | (with_reducible apply RetD.andAlso)
  | (with_reducible apply RetD.orElse)
  | (with_reducible apply RetD.guard)
  | (with_reducible apply RetD.bind_pure)
  | (with_reducible apply RetD.interFilter (by assumption))
  | (with_reducible apply RetD.bind)
  | (with_reducible apply RetD.bindP)
  | (with_reducible apply RetP.bind)
  | (with_reducible apply RetP.pure)
  | with_reducible exact RetP.error
  | (intro _ _ _ _)
  | (intro _ _)
  | (with_reducible apply RetD.ok)
  | (with_reducible apply RetD.pure)
  | assumption
  | (exact .atom _) | (exact .integer _) | (exact .nil)
  | (apply HashD.cons)
  | (exact hashD_isMember _)
  | (exact HashD.function _ _ _ _ _ (by simp))
  | (refine hashD_of_getMapKeys_eq ‹Term.getMapKeys _ _ = _› ?_ (List.mem_singleton.mpr rfl); assumption)
  | (rw [hashD_tuple3]; refine ⟨?_, ?_, ?_, fun _ h => by cases h⟩)
  | (rw [hashD_tuple2]; refine ⟨?_, ?_⟩)
  | (rw [hashD_tuple5]; refine ⟨by omega, ?_, ?_, ?_, ?_⟩)
  | (with_reducible apply node_new_hashD (by assumption))
  | (with_reducible apply RetD.post2 (by assumption))
  | (with_reducible apply RetD.post1 (by assumption))
  | (with_reducible apply RetD.post3 (by assumption))
  | (with_reducible apply RetD.post4 (by assumption))
  | (with_reducible apply RetD.mergeWith (by assumption))
  | (with_reducible apply RetD.intersectWith (by assumption))
  | (with_reducible apply RetD.mput)
  | (exact keyB_atom)
  | contradiction
  | (with_reducible apply RetD.mupdate)
  | (with_reducible apply RetD.mremove)
  | (with_reducible apply RetD.mget)
  | (with_reducible apply RetD.sunion)
  | (with_reducible apply RetD.sintersection)
  | (with_reducible apply RetD.ssubtract)
  | (refine (?_ : HashD _ _ _); simp_all only [hashD_tuple, List.forall_mem_cons, List.forall_mem_nil, and_true]; done)
  | split))

section
variable {N : Nat} {Lf : Term → Prop} (hN : 2 ^ 32 ≤ N)
  (hLeaf : ∀ v, Elixir.Module.Types.Descr.«bdd_leaf_new/2» (.atom "open") (Term.list [.atom "term"]) = .ok v → Lf v)
include hN hLeaf

theorem kind_ops_hashD :
    Post2 N Lf Elixir.Module.Types.Descr.«tuple_union/2» ∧ Post2 N Lf Elixir.Module.Types.Descr.«list_union/2» ∧
    Post2 N Lf Elixir.Module.Types.Descr.«map_union/2» ∧ Post2 N Lf Elixir.Module.Types.Descr.«tuple_intersection/2» ∧
    Post2 N Lf Elixir.Module.Types.Descr.«list_intersection/2» ∧ Post2 N Lf Elixir.Module.Types.Descr.«map_intersection/2» ∧
    Post2 N Lf Elixir.Module.Types.Descr.«list_difference/2» ∧ Post2 N Lf Elixir.Module.Types.Descr.«map_difference/2» ∧
    Post2 N Lf Elixir.Module.Types.Descr.«atom_union/2» ∧ Post2 N Lf Elixir.Module.Types.Descr.«atom_intersection/2» ∧
    Post2 N Lf Elixir.Module.Types.Descr.«atom_difference/2» := by
  have hu := (union_hashD (Lf := Lf) hN).1
  have hi := (inter_hashD (Lf := Lf) hN).1
  have hd := (diff_hashD (Lf := Lf) hN).1
  have hn := neg_hashD (Lf := Lf) hN
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro a b v run ha hb
    refine retD_iff.mp ?_ v run
    clear run
    first
    | unfold Elixir.Module.Types.Descr.«tuple_union/2»
    | unfold Elixir.Module.Types.Descr.«list_union/2»
    | unfold Elixir.Module.Types.Descr.«map_union/2»
    | unfold Elixir.Module.Types.Descr.«tuple_intersection/2»
    | unfold Elixir.Module.Types.Descr.«list_intersection/2»
    | unfold Elixir.Module.Types.Descr.«map_intersection/2»
    | unfold Elixir.Module.Types.Descr.«list_difference/2»
    | unfold Elixir.Module.Types.Descr.«map_difference/2»
    | unfold Elixir.Module.Types.Descr.«atom_union/2»
    | unfold Elixir.Module.Types.Descr.«atom_intersection/2»
    | unfold Elixir.Module.Types.Descr.«atom_difference/2»
    retd2

theorem leaf_new_hashD :
    RetD N Lf (Elixir.Module.Types.Descr.«bdd_leaf_new/2» (.atom "open") (Term.list [.atom "term"])) := by
  rw [retD_iff]
  intro v hv
  obtain ⟨h, run⟩ := leaf_new_term
  have lf := hLeaf _ run
  rw [run] at hv
  cases hv
  rw [hashD_tuple3]
  exact ⟨.integer _, .atom _, .cons _ _ (.atom _) .nil, fun _ _ => lf⟩

theorem tuple_difference_hashD : Post2 N Lf Elixir.Module.Types.Descr.«tuple_difference/2» := by
  have hd := (diff_hashD (Lf := Lf) hN).1
  have hn := neg_hashD (Lf := Lf) hN
  have hl := leaf_new_hashD hN hLeaf
  intro a b v run ha hb
  refine retD_iff.mp ?_ v run
  clear run
  unfold Elixir.Module.Types.Descr.«tuple_difference/2»
  retd2

theorem fun_ops_hashD (n : Nat) :
    Post2 N Lf (Elixir.Module.Types.Descr.«fun_union/2» (D n)) ∧
    Post2 N Lf (Elixir.Module.Types.Descr.«fun_intersection/2» (D n)) ∧
    Post2 N Lf (Elixir.Module.Types.Descr.«fun_difference/2» (D n)) := by
  have hu := (union_hashD (Lf := Lf) hN).1
  have hi := (inter_hashD (Lf := Lf) hN).1
  have hd := (diff_hashD (Lf := Lf) hN).1
  have cbU : ∀ a b c, HashD N Lf a → HashD N Lf b → HashD N Lf c → RetD N Lf ((D n).pure
      (.function false "Elixir.Module.Types.Descr" "-fun_repr_union/2-fun-0-" 3 #[]) #[a, b, c]) := by
    intro a b c ha hb hc
    rw [Erlang.program.«Elixir.Module.Types.Descr:-fun_repr_union/2-fun-0-/3».pure]
    unfold Elixir.Module.Types.Descr.«-fun_repr_union/2-fun-0-/3»
    exact RetD.post2 hu hb hc
  have cbI : ∀ a b c, HashD N Lf a → HashD N Lf b → HashD N Lf c → RetD N Lf ((D n).pure
      (.function false "Elixir.Module.Types.Descr" "-fun_repr_intersection/2-fun-0-" 3 #[]) #[a, b, c]) := by
    intro a b c ha hb hc
    rw [Erlang.program.«Elixir.Module.Types.Descr:-fun_repr_intersection/2-fun-0-/3».pure]
    unfold Elixir.Module.Types.Descr.«-fun_repr_intersection/2-fun-0-/3»
    retd2
  have cbD : ∀ a b c, HashD N Lf a → HashD N Lf b → HashD N Lf c → RetD N Lf ((D n).pure
      (.function false "Elixir.Module.Types.Descr" "-fun_repr_difference/2-fun-0-" 3 #[]) #[a, b, c]) := by
    intro a b c ha hb hc
    rw [Erlang.program.«Elixir.Module.Types.Descr:-fun_repr_difference/2-fun-0-/3».pure]
    unfold Elixir.Module.Types.Descr.«-fun_repr_difference/2-fun-0-/3»
    retd2
  have reprU : Post2 N Lf (Elixir.Module.Types.Descr.«fun_repr_union/2» (D n)) := by
    intro a b v run ha hb
    refine retD_iff.mp ?_ v run
    unfold Elixir.Module.Types.Descr.«fun_repr_union/2» Elixir.Module.Types.Descr.«symmetrical_merge/3»
    simp only [pure_bind]
    exact RetD.mergeWith cbU ha hb
  have reprI : Post2 N Lf (Elixir.Module.Types.Descr.«fun_repr_intersection/2» (D n)) := by
    intro a b v run ha hb
    refine retD_iff.mp ?_ v run
    unfold Elixir.Module.Types.Descr.«fun_repr_intersection/2» Elixir.Module.Types.Descr.«symmetrical_intersection/3»
    simp only [pure_bind]
    rw [retD_iff]
    intro w hw
    obtain ⟨x, hx, hw⟩ := bind_ok_inv hw
    obtain ⟨es, rfl⟩ := intersectWith_map hx
    exact retD_iff.mp (RetD.mfilter (retD_iff.mp (RetD.intersectWith cbI ha hb) _ hx)) w hw
  have reprD : Post2 N Lf (Elixir.Module.Types.Descr.«fun_repr_difference/2» (D n)) := by
    intro a b v run ha hb
    refine retD_iff.mp ?_ v run
    unfold Elixir.Module.Types.Descr.«fun_repr_difference/2»
    simp only [pure_bind]
    exact RetD.mfold cbD ha hb
  refine ⟨?_, ?_, ?_⟩
  all_goals
    intro a b v run ha hb
    refine retD_iff.mp ?_ v run
    clear run
    first
    | unfold Elixir.Module.Types.Descr.«fun_union/2»
    | unfold Elixir.Module.Types.Descr.«fun_intersection/2»
    | unfold Elixir.Module.Types.Descr.«fun_difference/2»
    retd2
theorem kind3_step (k : Nat)
    (cbU : ∀ a b c, HashD N Lf a → HashD N Lf b → HashD N Lf c → RetD N Lf ((D k).pure
      (.function false "Elixir.Module.Types.Descr" "bare_union" 3 #[]) #[a, b, c]))
    (cbI : ∀ a b c, HashD N Lf a → HashD N Lf b → HashD N Lf c → RetD N Lf ((D k).pure
      (.function false "Elixir.Module.Types.Descr" "bare_intersection" 3 #[]) #[a, b, c])) :
    Post3 N Lf (Elixir.Module.Types.Descr.«bare_union/3» (D k)) ∧
    Post3 N Lf (Elixir.Module.Types.Descr.«bare_intersection/3» (D k)) ∧
    Post3 N Lf (Elixir.Module.Types.Descr.«bare_difference/3» (D k)) := by
  obtain ⟨tu, lu, mu, ti, li, mi, ld, md, au, ai, ad⟩ := kind_ops_hashD hN hLeaf
  have td := tuple_difference_hashD hN hLeaf
  obtain ⟨fu, fi, fd⟩ := fun_ops_hashD hN hLeaf k
  have dynU : ∀ a b, HashD N Lf a → HashD N Lf b → RetD N Lf (Elixir.Module.Types.Descr.«dynamic_union/3» (D k) a b
      (.function false "Elixir.Module.Types.Descr" "bare_union" 3 #[])) := by
    intro a b ha hb
    unfold Elixir.Module.Types.Descr.«dynamic_union/3» Elixir.Module.Types.Descr.«symmetrical_merge/3»
    retd2
  have dynI : ∀ a b, HashD N Lf a → HashD N Lf b → RetD N Lf (Elixir.Module.Types.Descr.«dynamic_intersection/3» (D k) a b
      (.function false "Elixir.Module.Types.Descr" "bare_intersection" 3 #[])) := by
    intro a b ha hb
    unfold Elixir.Module.Types.Descr.«dynamic_intersection/3» Elixir.Module.Types.Descr.«symmetrical_intersection/3»
    retd2
  refine ⟨?_, ?_, ?_⟩
  all_goals
    intro x a b v run hx ha hb
    refine retD_iff.mp ?_ v run
    clear run
    first
    | unfold Elixir.Module.Types.Descr.«bare_union/3»
    | unfold Elixir.Module.Types.Descr.«bare_intersection/3»
    | unfold Elixir.Module.Types.Descr.«bare_difference/3»
    retd2
  all_goals first | exact dynU _ _ ‹_› ‹_› | exact dynI _ _ ‹_› ‹_›

theorem kind3_hashD : ∀ k,
    Post3 N Lf (Elixir.Module.Types.Descr.«bare_union/3» (D k)) ∧
    Post3 N Lf (Elixir.Module.Types.Descr.«bare_intersection/3» (D k)) ∧
    Post3 N Lf (Elixir.Module.Types.Descr.«bare_difference/3» (D k)) := by
  intro k
  induction k with
  | zero =>
    exact kind3_step hN hLeaf 0 (fun _ _ _ _ _ _ => RetD.bare_union_zero) (fun _ _ _ _ _ _ => RetD.bare_intersection_zero)
  | succ k ih =>
    refine kind3_step hN hLeaf (k + 1) (fun a b c ha hb hc => ?_) (fun a b c ha hb hc => ?_)
    · rw [Erlang.program.«Elixir.Module.Types.Descr:bare_union/3».pure]; exact RetD.post3 ih.1 ha hb hc
    · rw [Erlang.program.«Elixir.Module.Types.Descr:bare_intersection/3».pure]; exact RetD.post3 ih.2.1 ha hb hc

theorem cb_union (n : Nat) : ∀ a b c, HashD N Lf a → HashD N Lf b → HashD N Lf c → RetD N Lf ((D n).pure
    (.function false "Elixir.Module.Types.Descr" "bare_union" 3 #[]) #[a, b, c]) := by
  intro a b c ha hb hc
  cases n with
  | zero => exact RetD.bare_union_zero
  | succ k =>
    rw [Erlang.program.«Elixir.Module.Types.Descr:bare_union/3».pure]
    exact RetD.post3 (kind3_hashD hN hLeaf k).1 ha hb hc

theorem cb_intersection (n : Nat) : ∀ a b c, HashD N Lf a → HashD N Lf b → HashD N Lf c → RetD N Lf ((D n).pure
    (.function false "Elixir.Module.Types.Descr" "bare_intersection" 3 #[]) #[a, b, c]) := by
  intro a b c ha hb hc
  cases n with
  | zero => exact RetD.bare_intersection_zero
  | succ k =>
    rw [Erlang.program.«Elixir.Module.Types.Descr:bare_intersection/3».pure]
    exact RetD.post3 (kind3_hashD hN hLeaf k).2.1 ha hb hc

theorem cb_difference (n : Nat) : ∀ a b c, HashD N Lf a → HashD N Lf b → HashD N Lf c → RetD N Lf ((D n).pure
    (.function false "Elixir.Module.Types.Descr" "bare_difference" 3 #[]) #[a, b, c]) := by
  intro a b c ha hb hc
  cases n with
  | zero => exact RetD.bare_difference_zero
  | succ k =>
    rw [Erlang.program.«Elixir.Module.Types.Descr:bare_difference/3».pure]
    exact RetD.post3 (kind3_hashD hN hLeaf k).2.2 ha hb hc

theorem cb_dyndiff (n : Nat) : ∀ a b c, HashD N Lf a → HashD N Lf b → HashD N Lf c → RetD N Lf ((D n).pure
    (.function false "Elixir.Module.Types.Descr" "-dynamic_difference/3-fun-0-" 3
      #[.function false "Elixir.Module.Types.Descr" "bare_difference" 3 #[]]) #[a, b, c]) := by
  intro a b c ha hb hc
  cases n with
  | zero => rw [Lynx.Dispatcher.pure_apply_zero entry_dyndiff rfl]; exact RetD.error
  | succ k =>
    rw [Erlang.program.«Elixir.Module.Types.Descr:-dynamic_difference/3-fun-0-/3».pure]
    have cbD := cb_difference hN hLeaf k
    unfold Elixir.Module.Types.Descr.«-dynamic_difference/3-fun-0-/4»
    retd2
    all_goals
      apply cbD <;> first | assumption | (refine hashD_of_getMapKeys_eq ‹Term.getMapKeys _ _ = _› ?_ (List.mem_singleton.mpr rfl); assumption)


set_option maxHeartbeats 4000000 in
theorem bare_maps_hashD (n : Nat) {L R : List (Term × Term)} (hL : HashD N Lf (.map L)) (hR : HashD N Lf (.map R)) :
    RetD N Lf (Elixir.Module.Types.Descr.«bare_union/2» (D n) (.map L) (.map R)) ∧
    RetD N Lf (Elixir.Module.Types.Descr.«bare_intersection/2» (D n) (.map L) (.map R)) ∧
    RetD N Lf (Elixir.Module.Types.Descr.«dynamic_difference/3» (D n) (.map L) (.map R)
      (.function false "Elixir.Module.Types.Descr" "bare_difference" 3 #[])) := by
  have cbU := cb_union hN hLeaf n
  have cbI := cb_intersection hN hLeaf n
  have cbDD := cb_dyndiff hN hLeaf n
  refine ⟨?_, ?_, ?_⟩
  · unfold Elixir.Module.Types.Descr.«bare_union/2» Elixir.Module.Types.Descr.«symmetrical_merge/3»
    retd2
  · unfold Elixir.Module.Types.Descr.«bare_intersection/2» Elixir.Module.Types.Descr.«symmetrical_intersection/3»
    retd2
  · unfold Elixir.Module.Types.Descr.«dynamic_difference/3»
    retd2
    all_goals exact RetD.mfold cbDD hL hR

theorem bare_diff_maps_hashD (n : Nat) {L R : List (Term × Term)} (sL : mapLookup L (.atom "dynamic") = Option.none)
    (sR : mapLookup R (.atom "dynamic") = Option.none) (hL : HashD N Lf (.map L)) (hR : HashD N Lf (.map R)) :
    RetD N Lf (Elixir.Module.Types.Descr.«bare_difference/2» (D n) (.map L) (.map R)) := by
  by_cases emptyR : R = []
  · subst emptyR
    unfold Elixir.Module.Types.Descr.«bare_difference/2»
    simp [Erlang.erlang.«==/2»]
    exact RetD.pure hL
  · unfold Elixir.Module.Types.Descr.«bare_difference/2»
    simp [Erlang.erlang.«==/2», unfold_map, static_map sL, static_map sR, emptyR]
    exact (bare_maps_hashD hN hLeaf n hL hR).2.2

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Termination of emptiness checks by induction on the keys of a finite universe that the seen set has not seen
yet: every check either finds its key seen and stops, or adds a key of the universe, leaving fewer to see. -/

/-- Strong induction on how many keys of `U` a seen set has not seen. -/
theorem seen_induction (U : List Term) {Good : List (Term × Term) → Prop}
    (step : ∀ S, (∀ S', left U S' < left U S → Good S') → Good S) : ∀ S, Good S := by
  suffices h : ∀ n S, left U S ≤ n → Good S from fun S => h _ S (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro S hS; exact step S fun S' h => absurd h (by omega)
  | succ n ih => intro S hS; exact step S fun S' h => ih S' (by omega)

/-- Putting a key of the universe that is not seen yet leaves fewer keys to see. -/
theorem put_left {U : List Term} {S S' : List (Term × Term)} {k : Term} (mk : k ∈ U)
    (fresh : S.any (fun e => decide (Term.compareExact (Term.fuel k e.1) k e.1 = .eq)) = Bool.false)
    (put : Erlang.maps.«put/3» k (.atom "true") (.map S) = .ok (.map S')) : left U S' < left U S := by
  simp only [Erlang.maps.«put/3», Except.ok.injEq, Term.map.injEq] at put
  subst put
  rw [mapPut_fresh fresh]
  exact left_lt mk fresh

/-- Seen sets with fewer keys of `U` left than `S`. -/
def Below (U : List Term) (S : List (Term × Term)) (S' : List (Term × Term)) : Prop := left U S' < left U S

/-- What seen sets with fewer keys left decide gives element types that decide their emptiness there. -/
theorem elemOk_below {E : Term → Prop} {K : Nat} (U : List Term) (S : List (Term × Term))
    (hterm : E (.atom "term"))
    (hinter : ∀ {a b}, E a → E b → ∃ c, E c ∧ ∀ m, K ≤ m →
      Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c)
    (hnone : E (.map [])) (hpos : 1 ≤ K)
    (IH : ∀ S', left U S' < left U S →
      (∀ a, E a → ∃ b : Bool, ∀ m, K ≤ m →
        Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map S') = .ok (boolAtom b)) ∧
      (∀ a b, E a → E b → ∃ s : Bool, ∀ m, K ≤ m →
        Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D m) a b (.map S') = .ok (boolAtom s)) ∧
      (∀ a b, E a → E b → ∃ s : Bool, ∀ m, K ≤ m →
        Elixir.Module.Types.Descr.«subtype?/3» (D m) a b (.map S') = .ok (boolAtom s))) :
    ElemOk E K (Below U S) :=
  ⟨hterm, hinter, fun ha S' h => (IH S' h.holds).1 _ ha, hnone, hpos,
    fun ha hb S' h => (IH S' h.holds).2.1 _ _ ha hb, fun ha hb S' h => (IH S' h.holds).2.2 _ _ ha hb⟩

/-! Seen sets below a seen set stay below it when walks put more keys. -/

theorem seenK_mapPut (k v : Term) : ∀ (S : List (Term × Term)) (x : Term), seenK S x = Bool.true →
    seenK (mapPut k v S) x = Bool.true
  | [], x, h => by simp [seenK] at h
  | e :: rest, x, h => by
    simp only [mapPut]
    split
    · simpa [seenK] using h
    · simp only [seenK, List.any_cons, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (seenK_mapPut k v rest x h)

theorem put_le {U : List Term} {S S' : List (Term × Term)} {k : Term}
    (put : Erlang.maps.«put/3» k (.atom "true") (.map S) = .ok (.map S')) : left U S' ≤ left U S := by
  simp only [Erlang.maps.«put/3», Except.ok.injEq, Term.map.injEq] at put
  subst put
  unfold left
  refine List.countP_mono_left fun x _ h => ?_
  simp only [Bool.not_eq_true', Bool.not_eq_eq_eq_not, Bool.not_true] at h ⊢
  cases hs : seenK S x
  · rfl
  · rw [seenK_mapPut k _ S x hs] at h; cases h

/-- Seen sets below `S₀` stay below it after any put. -/
theorem below_put {U : List Term} {S₀ S S' : List (Term × Term)} {k : Term} (h : SeenP (Below U S₀) S)
    (put : Erlang.maps.«put/3» k (.atom "true") (.map S) = .ok (.map S')) : SeenP (Below U S₀) S' :=
  ⟨Nat.lt_of_le_of_lt (put_le put) h.holds⟩

/-- A fresh key of the universe put at `S₀` gives a seen set below it. -/
theorem below_fresh {U : List Term} {S₀ S' : List (Term × Term)} {k : Term} (mk : k ∈ U)
    (fresh : seenK S₀ k = Bool.false)
    (put : Erlang.maps.«put/3» k (.atom "true") (.map S₀) = .ok (.map S')) : SeenP (Below U S₀) S' :=
  ⟨put_left mk fresh put⟩

/-- Seen-set predicates that every put keeps. -/
def Down (P : List (Term × Term) → Prop) : Prop :=
  ∀ (S S' : List (Term × Term)) (k : Term), SeenP P S →
    Erlang.maps.«put/3» k (.atom "true") (.map S) = .ok (.map S') → SeenP P S'

theorem below_down (U : List Term) (S₀ : List (Term × Term)) : Down (Below U S₀) :=
  fun _ _ _ h put => below_put h put

section
variable {E Dm : Term → Prop} {K : Nat} {P : List (Term × Term) → Prop}

/-- Domains of function types, as `domOk` builds them, at the seen sets `P` allows when puts keep `P`. -/
theorem domOkP (ops : ElemOk E K P) (dops : ElemDiff E K) (fops : ElemFun E K P) (hnone : E (.map []))
    (tail : TailOk E) (hD : Down P) : DomOk (TupC E) E (K + 3) P := by
  have hterm := ops.term
  refine ⟨fun l hl => ?_, ⟨[], rfl, ⟨fun q h => by simp [mapLookup] at h, fun name w h => by simp [mapLookup] at h⟩,
    fun q h => by simp [mapLookup] at h⟩, fun ⟨X, e, _⟩ => ⟨X, e⟩, fun {a b} ha hb => ?_, fun {a b} ha hb => ?_,
    fun {a b} ha hb => ?_, fun {a} ha S hS => ?_, fun {a b} ha hb S hS => ?_⟩
  · obtain ⟨k, run⟩ := args_domainG l fun e me => fops.static (hl e me)
    have look : ∀ q, mapLookup [(Term.atom "tuple", Term.tuple #[.integer k, .atom "closed", Term.list l])] q =
        if compareExact (fuel q (.atom "tuple")) q (.atom "tuple") = .eq then some (.tuple #[.integer k, .atom "closed", Term.list l])
        else Option.none := by
      intro q; by_cases e : compareExact (fuel q (.atom "tuple")) q (.atom "tuple") = .eq <;> simp [mapLookup, e]
    refine ⟨_, ⟨_, rfl, ⟨fun q h => ?_, fun name w h => ?_⟩, fun q h => ?_⟩, run⟩
    · rw [look] at h; split at h
      · rename_i e; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((compareExact_eq_atom _ _).mp e)))))
      · simp at h
    · rw [look] at h; split at h
      · rename_i e
        simp only [atom_compareExact_eq, Term.atom.injEq] at e
        subst e
        simp at h; subst h
        exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Bdd.leaf_iff.mpr
          ⟨⟨k, "closed", l, rfl, Or.inr rfl, hl⟩, fun ⟨_, e⟩ => by simp at e⟩)⟩))
      · simp at h
    · rw [look] at h; split at h
      · rename_i e; exact (compareExact_eq_atom _ _).mp e
      · simp at h
  · obtain ⟨A, rfl, nA, tA⟩ := ha
    obtain ⟨B, rfl, nB, tB⟩ := hb
    obtain ⟨U, run, nU, keys⟩ := nest_union A B nA nB
    exact ⟨_, ⟨U, rfl, nU, fun q h => (keys q h).elim (tA q) (tB q)⟩, fun m hm => run m (by omega)⟩
  · obtain ⟨A, rfl, nA, tA⟩ := ha
    obtain ⟨B, rfl, nB, -⟩ := hb
    obtain ⟨C, run, nC, keys⟩ := nest_inter A B nA nB
    exact ⟨_, ⟨C, rfl, nC, fun q h => tA q (keys q h)⟩, fun m hm => run m (by omega)⟩
  · obtain ⟨A, rfl, nA, tA⟩ := ha
    obtain ⟨B, rfl, nB, -⟩ := hb
    obtain ⟨C, run, nC, keys⟩ := nest_diff_fold hterm (.map A) A B nA nB (Or.inl rfl)
    exact ⟨_, ⟨C, rfl, nC, fun q h => tA q (keys q h)⟩, fun m hm => run m (by omega)⟩
  · obtain ⟨A, rfl, nA, tA⟩ := ha
    obtain ⟨b, hb⟩ := nest_empty ops dops hnone tail nA S ⟨Bool.false, fun w h => by
      have := tA _ (by rw [h]; rfl); simp at this⟩ ⟨Bool.false, fun w h => by
      have := tA _ (by rw [h]; rfl); simp at this⟩ (fun _ _ _ _ _ S' put => hD S S' _ hS put)
    exact ⟨b, fun m hm => hb m (by omega)⟩
  · obtain ⟨A, rfl, nA, tA⟩ := ha
    obtain ⟨B, rfl, nB, -⟩ := hb
    have tupleEmpty : ∀ x, NField E "tuple" x →
        BoolAt (K + 1) (fun m => Elixir.Module.Types.Descr.«empty_key?/3» (D m) (.atom "tuple") x (.map S)) := by
      intro x hx
      have fx : OField (TupleOk E) x := by
        rcases hx with ⟨n, -⟩ | ⟨e, -⟩ | ⟨-, fx⟩ | ⟨e, -⟩ | ⟨e, -⟩
        · exact absurd rfl n
        all_goals first | exact fx | simp at e
      obtain ⟨b, hb⟩ := tuple_total ops dops S fx (fun _ S' put => hD S S' _ hS put)
      exact ⟨b, fun m hm => by dsimp only; unfold Elixir.Module.Types.Descr.«empty_key?/3»; exact hb m hm⟩
    obtain ⟨b, hb⟩ := static_sub_maps (K + 1) A B (.map S) nA.static (fun e me y hy => by
        have hx := mapLookup_of_mem_mapEntries me
        have key := tA e.1 (by rw [hx]; rfl)
        rw [key] at hx hy ⊢
        obtain ⟨r, run, k⟩ := nfield_diff hterm (nA.fields _ _ hx) (nB.fields _ _ hy)
        exact ⟨r, fun m hm => by obtain ⟨n, rfl, -⟩ := succ_of_le (show 1 ≤ m by omega); exact run n,
          fun kk => tupleEmpty r (k kk)⟩)
      (fun e me _ => by
        have hx := mapLookup_of_mem_mapEntries me
        have key := tA e.1 (by rw [hx]; rfl)
        rw [key] at hx ⊢
        exact tupleEmpty e.2 (nA.fields _ _ hx))
    exact ⟨b, fun m hm => hb m (by omega)⟩

/-- The keys the emptiness walk of the field `name` puts, when not seen yet, give seen sets `P` allows. -/
def KeysP (P : List (Term × Term) → Prop) (S : List (Term × Term)) (name : String) (x : Term) : Prop :=
  ((name = "tuple" ∨ name = "map" ∨ name = "list") → seenK S (.cons (.atom name) x) = Bool.false → ∀ S',
    Erlang.maps.«put/3» (.cons (.atom name) x) (.atom "true") (.map S) = .ok (.map S') → SeenP P S') ∧
  (name = "fun" → ∀ k b, FunKey x k b → seenK S (.cons k b) = Bool.false →
    SeenP P (mapPut (.cons k b) (.atom "true") S))

/-- Fields of nested types decide their emptiness, at the seen sets their walks allow. -/
theorem nfield_emptyP {J : Nat} (ops : ElemOk E K P) (dops : ElemDiff E K) (jops : ElemDisj E K P)
    (fj : ElemDisj E J P) (hJ : J + 3 ≤ K) (fops : ElemFun E K P) (dm : DomOk Dm E K P)
    (hnone : E (.map [])) (tail : TailOk E) {name : String} {x : Term} (hx : NField E name x)
    (S : List (Term × Term)) (hK : KeysP P S name x) :
    BoolAt (K + 5) (fun m => Elixir.Module.Types.Descr.«empty_key?/3» (D m) (.atom name) x (.map S)) := by
  rcases hx with ⟨nt, nm, nl, nf, fx⟩ | ⟨rfl, fx⟩ | ⟨rfl, fx⟩ | ⟨rfl, fx⟩ | ⟨rfl, fx⟩
  · rcases fx with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨nb, na, tx⟩
    · exact ⟨Bool.false, fun m _ => by dsimp only; rw [Elixir.Module.Types.Descr.«empty_key?/3».eq_def]; rfl⟩
    · exact ⟨Bool.false, fun m _ => by dsimp only; rw [Elixir.Module.Types.Descr.«empty_key?/3».eq_def]; rfl⟩
    · simp [topValue] at tx
  · obtain ⟨b, hb⟩ := fun_total ops dops fops fj hJ dm hnone fx S (hK.2 rfl)
    exact ⟨b, fun m hm => by dsimp only; unfold Elixir.Module.Types.Descr.«empty_key?/3»; exact hb m hm⟩
  · obtain ⟨b, hb⟩ := tuple_total ops dops S fx (hK.1 (Or.inl rfl))
    exact ⟨b, fun m hm => by dsimp only; unfold Elixir.Module.Types.Descr.«empty_key?/3»; exact hb m (by omega)⟩
  · obtain ⟨b, hb⟩ := map_total ops dops jops S fx (hK.1 (Or.inr (Or.inl rfl)))
    exact ⟨b, fun m hm => by dsimp only; unfold Elixir.Module.Types.Descr.«empty_key?/3»; exact hb m (by omega)⟩
  · obtain ⟨b, hb⟩ := list_total ops dops tail S fx (hK.1 (Or.inr (Or.inr rfl)))
    exact ⟨b, fun m hm => by dsimp only; unfold Elixir.Module.Types.Descr.«empty_key?/3»; exact hb m (by omega)⟩


/-- Disjointness walks of BDDs, as `bdd_disjoint_total`, asking for their lines only at the seen set they put their
key in, when it is not seen yet. -/
theorem bdd_disjoint_totalP (kind top0 : Term) (Kb : Nat) (Inv L : Term → Prop)
    (htop : Elixir.Module.Types.Descr.«bdd_line_top/1» kind = .ok top0) (hInv : Inv top0)
    (S : List (Term × Term)) {x y : Term}
    (inter : seenK S (.cons (.tuple #[.atom "disjoint", kind]) (.cons x y)) = Bool.false → ∀ S',
      Erlang.maps.«put/3» (.cons (.tuple #[.atom "disjoint", kind]) (.cons x y)) (.atom "true") (.map S) = .ok (.map S') →
      ∀ p t, Inv p → L t →
      (∀ m, Kb ≤ m → Elixir.Module.Types.Descr.«bdd_line_intersection/4» (D m) kind p t (.map S') = .ok (.atom "empty")) ∨
        ∃ p', Inv p' ∧ (∃ a b, p' = .tuple #[a, b]) ∧
          ∀ m, Kb ≤ m → Elixir.Module.Types.Descr.«bdd_line_intersection/4» (D m) kind p t (.map S') = .ok p')
    (line : seenK S (.cons (.tuple #[.atom "disjoint", kind]) (.cons x y)) = Bool.false → ∀ S',
      Erlang.maps.«put/3» (.cons (.tuple #[.atom "disjoint", kind]) (.cons x y)) (.atom "true") (.map S) = .ok (.map S') →
      ∀ p negs, Inv p → (∀ t ∈ negs, L t) →
      BoolAt Kb (fun m => Elixir.Module.Types.Descr.«bdd_line_empty?/4» (D m) kind p (Term.list negs) (.map S')))
    {okx oky : Term → Prop} (wx : Bdd okx x) (lx : ∀ t, okx t → L t)
    (wy : Bdd oky y) (ly : ∀ t, oky t → L t)
    (same : BoolAt Kb (fun m => Elixir.Module.Types.Descr.«empty_key?/3» (D m) kind x (.map S))) :
    BoolAt Kb (fun m => Elixir.Module.Types.Descr.«bdd_disjoint?/4» (D m) kind x y (.map S)) := by
  by_cases xb : x = .atom "bdd_bot"
  · subst xb
    exact ⟨Bool.true, fun m _ => by dsimp only; unfold Elixir.Module.Types.Descr.«bdd_disjoint?/4»; rfl⟩
  by_cases yb : y = .atom "bdd_bot"
  · subst yb
    refine ⟨Bool.true, fun m _ => ?_⟩
    dsimp only
    unfold Elixir.Module.Types.Descr.«bdd_disjoint?/4»
    split <;> simp_all [boolAtom]
  have unfold3 : ∀ m (g : Except Exception Term → Prop),
      g (if compareExact (fuel y x) y x = .eq then Elixir.Module.Types.Descr.«empty_key?/3» (D m) kind x (.map S)
        else Elixir.Module.Types.Descr.«bdd_disjoint?/4» (D m) kind x y (.map S)) →
      g (Elixir.Module.Types.Descr.«bdd_disjoint?/4» (D m) kind x y (.map S)) := by
    intro m g h
    by_cases e : compareExact (fuel y x) y x = .eq
    · rw [if_pos e] at h
      unfold Elixir.Module.Types.Descr.«bdd_disjoint?/4»
      split
      · exact absurd rfl xb
      · exact absurd rfl yb
      · simpa [Erlang.erlang.«=:=/2», Lynx.Except.guard, e, Term.true] using h
    · rwa [if_neg e] at h
  by_cases e : compareExact (fuel y x) y x = .eq
  · obtain ⟨b, hb⟩ := same
    exact ⟨b, fun m hm => by dsimp only; exact unfold3 m (· = _) (by rw [if_pos e]; exact hb m hm)⟩
  by_cases seen : S.any (fun e => decide (Term.compareExact (Term.fuel (.cons (.tuple #[.atom "disjoint", kind]) (.cons x y)) e.1) (.cons (.tuple #[.atom "disjoint", kind]) (.cons x y)) e.1 = .eq)) = Bool.true
  · exact ⟨Bool.true, fun m _ => by
      dsimp only
      unfold Elixir.Module.Types.Descr.«bdd_disjoint?/4»
      split
      · exact absurd rfl xb
      · exact absurd rfl yb
      · simp [Erlang.erlang.«=:=/2», Lynx.Except.guard, e, Term.false, Erlang.erlang.«is_map_key/2», seen,
          Term.true, boolAtom]⟩
  have fresh : S.any (fun e => decide (Term.compareExact (Term.fuel (.cons (.tuple #[.atom "disjoint", kind]) (.cons x y)) e.1) (.cons (.tuple #[.atom "disjoint", kind]) (.cons x y)) e.1 = .eq)) = Bool.false := by
    simpa using seen
  obtain ⟨S', put⟩ : ∃ S', Erlang.maps.«put/3» (.cons (.tuple #[.atom "disjoint", kind]) (.cons x y)) (.atom "true")
      (.map S) = .ok (.map S') := by
    simp [Erlang.maps.«put/3»]
  have walkY : ∀ p negs, Inv p → (∀ t ∈ negs, L t) →
      BoolAt Kb (fun m => Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D m) kind p (Term.list negs)
        (.atom "bdd_top") y (.map S')) := by
    intro p negs hp hn
    by_cases yt : y = .atom "bdd_top"
    · subst yt
      obtain ⟨b, hb⟩ := line fresh S' put p negs hp hn
      exact ⟨b, fun m hm => by dsimp only; rw [lines_top]; exact hb m hm⟩
    · obtain ⟨b, hb⟩ := lines_total kind Kb S' Inv L (inter fresh S' put) (line fresh S' put) wy ly p negs hp hn
      exact ⟨b, fun m hm => by dsimp only; rw [lines_top_next _ _ _ _ _ _ yt]; exact hb m hm⟩
  have walkXY : BoolAt Kb (fun m => Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D m) kind top0 .nil x
      y (.map S')) := by
    have := lines_total_next kind y Kb S' Inv L (inter fresh S' put) walkY wx lx top0 [] hInv (by simp)
    simpa [Term.list] using this
  obtain ⟨b, hb⟩ := walkXY
  refine ⟨b, fun m hm => ?_⟩
  dsimp only
  unfold Elixir.Module.Types.Descr.«bdd_disjoint?/4»
  split
  · exact absurd rfl xb
  · exact absurd rfl yb
  · simp [Erlang.erlang.«=:=/2», Lynx.Except.guard, e, Term.false, Erlang.erlang.«is_map_key/2», fresh, put, htop]
    exact hb m hm

/-- Fields of nested types decide their disjointness, at the seen sets their walks allow. -/
theorem nfield_disjointP {J : Nat} (ops : ElemOk E K P) (dops : ElemDiff E K) (jops : ElemDisj E K P)
    (fj : ElemDisj E J P) (hJ : J + 3 ≤ K) (fops : ElemFun E K P)
    (dm : DomOk Dm E K P) (hnone : E (.map [])) (tail : TailOk E) {name : String} {x y : Term} (hx : NField E name x)
    (hy : NField E name y) (nm : name = "map" ∨ name = "tuple" ∨ name = "list") (S : List (Term × Term))
    (hK : KeysP P S name x)
    (hd : seenK S (.cons (.tuple #[.atom "disjoint", .atom name]) (.cons x y)) = Bool.false → ∀ S',
      Erlang.maps.«put/3» (.cons (.tuple #[.atom "disjoint", .atom name]) (.cons x y)) (.atom "true") (.map S) =
        .ok (.map S') → SeenP P S') :
    BoolAt (K + 5) (fun m => Elixir.Module.Types.Descr.«bdd_disjoint?/4» (D m) (.atom name) x y (.map S)) := by
  have same := nfield_emptyP ops dops jops fj hJ fops dm hnone tail hx S hK
  rcases hx with ⟨nt, nm', nl, -, -⟩ | ⟨rfl, -⟩ | ⟨rfl, fx⟩ | ⟨rfl, fx⟩ | ⟨rfl, fx⟩
  · rcases nm with rfl | rfl | rfl <;> simp_all
  · simp at nm
  · have fy : OField (TupleOk E) y := by
      rcases hy with h | ⟨e, -⟩ | ⟨-, fy⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> first | exact fy | simp_all
    have wl : ∀ {w}, OField (TupleOk E) w → Bdd (TupleLit E) w := fun {w} f => by
      rcases f with ⟨k, rfl⟩ | wx
      · exact Bdd.leaf_iff.mpr ⟨k, "open", [], rfl, Or.inl rfl, by simp⟩
      · exact wx.mono fun _ h => h.1
    refine bdd_disjoint_totalP (.atom "tuple") (.tuple #[.atom "open", .nil]) (K + 5) (TuplePos E) (TupleLit E) rfl
      ⟨"open", [], rfl, Or.inl rfl, by simp⟩ S (fun fr S' put p t hp ht => ?_) (fun fr S' put p negs hp hn => ?_) (wl fx)
      (fun _ h => h) (wl fy) (fun _ h => h) same
    · haveI := hd fr S' put
      simp only [line_inter_tuple]
      rcases line_ok ops hp ht with line | ⟨p', hp', line⟩
      · exact Or.inl fun m hm => line m _ (by omega)
      · refine Or.inr ⟨p', hp', ?_, fun m hm => line m _ (by omega)⟩
        obtain ⟨_, _, rfl, _⟩ := hp'
        exact ⟨_, _, rfl⟩
    · haveI := hd fr S' put
      obtain ⟨tag, l, rfl, -, el⟩ := hp
      obtain ⟨b, hb⟩ := line_seen_total (tag := tag) ops dops S' el hn
      exact ⟨b, fun m hm => by dsimp only; rw [line_empty_tuple]; exact hb m (by omega)⟩
  · have fy : OField (MapOk E) y := by
      rcases hy with h | ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, fy⟩ | ⟨e, -⟩ <;> first | exact fy | simp_all
    have wl : ∀ {w}, OField (MapOk E) w → Bdd (MapLit E) w := fun {w} f => by
      rcases f with ⟨k, rfl⟩ | wx
      · exact Bdd.leaf_iff.mpr ⟨k, .atom "open", [], rfl, MapTag.atom_open, by simp⟩
      · exact wx.mono fun _ h => h.1
    refine bdd_disjoint_totalP (.atom "map") (.tuple #[.atom "open", .nil]) (K + 5) (MapPos E) (MapLit E) rfl
      ⟨.atom "open", [], rfl, MapTag.atom_open, by simp⟩ S (fun fr S' put p t hp ht => ?_) (fun fr S' put p negs hp hn => ?_)
      (wl fx) (fun _ h => h) (wl fy) (fun _ h => h) same
    · haveI := hd fr S' put
      simp only [line_inter_map]
      rcases map_line_ok ops S' hp ht with line | ⟨p', hp', line⟩
      · exact Or.inl fun m hm => line m (by omega)
      · refine Or.inr ⟨p', hp', ?_, fun m hm => line m (by omega)⟩
        obtain ⟨_, _, rfl, _⟩ := hp'
        exact ⟨_, _, rfl⟩
    · haveI := hd fr S' put
      obtain ⟨tag, l, rfl, gt, hl⟩ := hp
      obtain ⟨b, hb⟩ := init_total ops dops jops S' gt hl hn
      exact ⟨b, fun m hm => by dsimp only; rw [line_empty_map]; exact hb m (by omega)⟩
  · have fy : Bdd (LLit E) y := by
      rcases hy with h | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, fy⟩ <;> first | exact fy | simp_all
    refine bdd_disjoint_totalP (.atom "list") (.tuple #[.atom "term", .atom "term"]) (K + 5) (ListPos E) (LLit E) rfl
      ⟨_, _, rfl, ops.term, ops.term⟩ S (fun fr S' put p t hp ht => ?_) (fun fr S' put p negs hp hn => ?_) fx (fun _ h => h) fy
      (fun _ h => h) same
    · haveI := hd fr S' put
      simp only [line_inter_list]
      obtain ⟨q, hq, run⟩ := list_line_ok ops hp ht S'
      rcases hq with rfl | hq
      · exact Or.inl fun m hm => run m (by omega)
      · refine Or.inr ⟨q, hq, ?_, fun m hm => run m (by omega)⟩
        obtain ⟨a, b, rfl, -⟩ := hq
        exact ⟨a, b, rfl⟩
    · haveI := hd fr S' put
      obtain ⟨a, b, rfl, ha, hb⟩ := hp
      obtain ⟨bl, hbl⟩ := line_list_total ops dops tail S' ha hb hn
      exact ⟨bl, fun m hm => by dsimp only; rw [line_empty_list]; exact hbl m (by omega)⟩


/-! Nodes of any group: their checks are the checks of their expansions. -/

def IsTriple (n : Term) : Prop := ∃ x y z, n = .tuple #[x, y, z]

/-- How the checks unfold a type into the map `R`: the top type, a map, or a node expanding to either. -/
def Unf (d : Dispatcher) (a : Term) (R : List (Term × Term)) : Prop :=
  (a = .atom "term" ∧ Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map R)) ∨ a = .map R ∨
    (IsTriple a ∧ ∃ r, Elixir.Module.Types.Descr.«expand_node/1» d a = .ok r ∧
      ((r = .atom "term" ∧ Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map R)) ∨ r = .map R))

theorem unfold_term (d : Dispatcher) :
    Elixir.Module.Types.Descr.«unfold/1» d (.atom "term") = Elixir.Module.Types.Descr.«unfolded_term/0» := by
  rw [Elixir.Module.Types.Descr.«unfold/1».eq_def]; rfl

theorem gmk_atom (ks : List Term) (s : String) : getMapKeys ks (.atom s) = [] := rfl
theorem gmk_tuple (ks : List Term) (xs : Array Term) : getMapKeys ks (.tuple xs) = [] := rfl

theorem unf_sub3 (d : Dispatcher) {a b : Term} {A B : List (Term × Term)} (ha : Unf d a A) (hb : Unf d b B)
    (sA : mapLookup A (.atom "dynamic") = Option.none) (sB : mapLookup B (.atom "dynamic") = Option.none) (Sm : Term) :
    Elixir.Module.Types.Descr.«subtype?/3» d a b Sm =
      Elixir.Module.Types.Descr.«subtype_static?/3» d (.map A) (.map B) Sm := by
  rw [← sub3_static d (.map A) (.map B) Sm (Or.inr rfl) (Or.inr rfl) sA sB]
  unfold Elixir.Module.Types.Descr.«subtype?/3»
  rcases ha with ⟨rfl, ta⟩ | rfl | ⟨⟨x, y, z, rfl⟩, r, ra, ⟨rfl, ta⟩ | rfl⟩ <;>
  rcases hb with ⟨rfl, tb⟩ | rfl | ⟨⟨x', y', z', rfl⟩, r', rb, ⟨rfl, tb⟩ | rfl⟩ <;>
  (try (have e := ta.symm.trans tb; simp only [Except.ok.injEq, Term.map.injEq] at e; subst e)) <;>
  simp [*, unfold_map, unfold_term, Erlang.erlang.«is_map_key/2», any_key, Lynx.Except.andAlso,
    Erlang.erlang.«/=/2»]


theorem unf_edsub (d : Dispatcher) {a b : Term} {A B : List (Term × Term)} (ha : Unf d a A) (hb : Unf d b B)
    (nb : b ≠ .atom "term") (sA : mapLookup A (.atom "dynamic") = Option.none)
    (sB : mapLookup B (.atom "dynamic") = Option.none) (Sm : Term) :
    Elixir.Module.Types.Descr.«empty_difference_subtype?/3» d a b Sm =
      Elixir.Module.Types.Descr.«empty_difference_subtype?/3» d (.map A) (.map B) Sm := by
  rw [Elixir.Module.Types.Descr.«empty_difference_subtype?/3».eq_def,
    Elixir.Module.Types.Descr.«empty_difference_subtype?/3».eq_def]
  rcases hb with ⟨rfl, tb⟩ | rfl | ⟨⟨x', y', z', rfl⟩, r', rb, ⟨rfl, tb⟩ | rfl⟩
  · exact absurd rfl nb
  all_goals
    rcases ha with ⟨rfl, ta⟩ | rfl | ⟨⟨x, y, z, rfl⟩, r, ra, ⟨rfl, ta⟩ | rfl⟩ <;>
    (try (have e := ta.symm.trans tb; simp only [Except.ok.injEq, Term.map.injEq] at e; subst e)) <;>
    simp [*, unfold_map, unfold_term, gmk_atom, gmk_tuple, getMapKeys_single]


theorem empty_node_seen (d : Dispatcher) {n : Term} (hn : IsTriple n) {S : List (Term × Term)}
    (seen : seenK S n = Bool.true) :
    Elixir.Module.Types.Descr.«empty_seen?/2» d n (.map S) = .ok (.atom "true") := by
  obtain ⟨x, y, z, rfl⟩ := hn
  simp only [seenK] at seen
  rw [Elixir.Module.Types.Descr.«empty_seen?/2».eq_def]
  simp [Erlang.erlang.«is_map_key/2», seen, Term.true]

theorem empty_node_fresh (d : Dispatcher) {n r : Term} (hn : IsTriple n) {S S' : List (Term × Term)}
    (fresh : seenK S n = Bool.false) (put : Erlang.maps.«put/3» n (.atom "true") (.map S) = .ok (.map S'))
    (run : Elixir.Module.Types.Descr.«expand_node/1» d n = .ok r) :
    Elixir.Module.Types.Descr.«empty_seen?/2» d n (.map S) = Elixir.Module.Types.Descr.«empty_seen?/2» d r (.map S') := by
  obtain ⟨x, y, z, rfl⟩ := hn
  simp only [seenK] at fresh
  conv => lhs; rw [Elixir.Module.Types.Descr.«empty_seen?/2».eq_def]
  simp [Erlang.erlang.«is_map_key/2», fresh, Term.false, put, run]

theorem left_le_nil (U : List Term) (S : List (Term × Term)) : left U S ≤ left U [] := by
  unfold left
  refine List.countP_mono_left fun x _ _ => ?_
  simp [seenK]

/-! The induction step. -/

/-- The keys the emptiness walks of the field `name` put in seen sets lie in the universe `U`. -/
def FieldKeys (U : List Term) (name : String) (x : Term) : Prop :=
  ((name = "tuple" ∨ name = "map" ∨ name = "list") → .cons (.atom name) x ∈ U) ∧
    (name = "fun" → ∀ k b, FunKey x k b → .cons k b ∈ U)

/-- Fields of nested types whose walks put keys of the universe `U`. -/
def FU (E : Term → Prop) (U : List Term) (G : String → Term → Prop) (name : String) (x : Term) : Prop :=
  NField E name x ∧ FieldKeys U name x ∧ G name x

/-- Nested types whose walks put keys of the universe `U`. -/
def NestU (E : Term → Prop) (U : List Term) (G : String → Term → Prop) (M : List (Term × Term)) : Prop :=
  NestFields E M ∧ ∀ name w, mapLookup M (.atom name) = some w → FieldKeys U name w ∧ G name w

/-- Element types over a finite universe of keys `U`: closed under the operations of the walks, the top type,
nested types whose fields put keys of `U`, or nodes of `U` expanding to element types that are the top type or
static maps, at every call depth from `K`. -/
structure TotOk (E : Term → Prop) (U : List Term) (G : String → Term → Prop) (K : Nat) : Prop where
  term : E (.atom "term")
  none : E (.map [])
  pos : 1 ≤ K
  inter : ∀ {a b}, E a → E b → ∃ c, E c ∧ ∀ m, K ≤ m →
    Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c
  dops : ElemDiff E K
  union : ∀ {a b}, E a → E b → ∃ c, E c ∧ ∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_union/2» (D m) a b = .ok c
  static : ∀ {a}, E a → StaticG a
  tail : TailOk E
  termKeys : ∃ T, Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T) ∧ NestU E U G T
  shape : ∀ {a}, E a → a = .atom "term" ∨ (∃ M, a = .map M ∧ NestU E U G M) ∨
    (IsTriple a ∧ a ∈ U ∧ ∃ r, E r ∧ (r = .atom "term" ∨ ∃ R, r = .map R ∧ NestU E U G R) ∧
      ∀ m, K ≤ m → Elixir.Module.Types.Descr.«expand_node/1» (D m) a = .ok r)
  fdiff : ∀ name x y, FU E U G name x → FU E U G name y → ∃ r, (∀ n,
    Elixir.Module.Types.Descr.«bare_difference/3» (D (n + 1)) (.atom name) x y = .ok r) ∧
      (kept (.atom name, r) = Bool.true → FU E U G name r)
  finter : ∀ name x y, FU E U G name x → FU E U G name y → ∃ r, (∀ n,
    Elixir.Module.Types.Descr.«bare_intersection/3» (D (n + 1)) (.atom name) x y = .ok r) ∧
      (kept (.atom name, r) = Bool.true → FU E U G name r)
  disjKey : ∀ name x y, FU E U G name x → FU E U G name y → (name = "map" ∨ name = "tuple" ∨ name = "list") →
    .cons (.tuple #[.atom "disjoint", .atom name]) (.cons x y) ∈ U

/-- What the checks decide at a seen set: emptiness, subtyping, and disjointness of element types. -/
def Good (E : Term → Prop) (Kd : Nat) (S : List (Term × Term)) : Prop :=
  ∀ a b, E a → E b →
    BoolAt Kd (fun m => Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map S)) ∧
    BoolAt Kd (fun m => Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D m) a b (.map S)) ∧
    BoolAt Kd (fun m => Elixir.Module.Types.Descr.«subtype?/3» (D m) a b (.map S)) ∧
    BoolAt Kd (fun m => Elixir.Module.Types.Descr.«disjoint_seen?/3» (D m) a b (.map S))


theorem Good.mono {E : Term → Prop} {Kd Kd' : Nat} {S : List (Term × Term)} (g : Good E Kd S) (le : Kd ≤ Kd') :
    Good E Kd' S := fun a b ha hb =>
  let ⟨e, s, gs, dj⟩ := g a b ha hb
  ⟨e.mono le, s.mono le, gs.mono le, dj.mono le⟩

theorem fieldKeys_below {U : List Term} {S₀ : List (Term × Term)} {name : String} {x : Term}
    (hk : FieldKeys U name x) : KeysP (Below U S₀) S₀ name x :=
  ⟨fun nm fr S' put => below_fresh (hk.1 nm) fr put,
    fun nf k b fk fr => below_fresh (hk.2 nf k b fk) fr (by simp [Erlang.maps.«put/3»])⟩

/-- The induction step: what seen sets with fewer keys of `U` left decide, `S₀` decides too, a few call depths
higher. -/
theorem good_step {E : Term → Prop} {U : List Term} {G : String → Term → Prop} {K : Nat} (T : TotOk E U G K) {Kd : Nat} (hKd : K ≤ Kd)
    (S₀ : List (Term × Term)) (IH : ∀ S', left U S' < left U S₀ → Good E Kd S') : Good E (Kd + 14) S₀ := by
  -- What the seen sets below `S₀` decide.
  have ops : ElemOk E Kd (Below U S₀) := elemOk_below U S₀ T.term
    (fun ha hb => let ⟨c, hc, run⟩ := T.inter ha hb; ⟨c, hc, fun m hm => run m (by omega)⟩) T.none
    (by have := T.pos; omega)
    (fun S' h => ⟨fun a ha => IH S' h a a ha ha |>.1, fun a b ha hb => IH S' h a b ha hb |>.2.1,
      fun a b ha hb => IH S' h a b ha hb |>.2.2.1⟩)
  have dops : ElemDiff E Kd := T.dops.mono hKd
  have jops : ElemDisj E Kd (Below U S₀) :=
    ⟨fun ha hb S' h => (IH S' h.holds _ _ ha hb).2.2.2.mono (by omega)⟩
  have noNil : ¬SeenP (Below U S₀) [] := fun h => by
    have := h.holds; have := left_le_nil U S₀; simp only [Below] at *; omega
  have fops : ElemFun E Kd (Below U S₀) :=
    ⟨T.static, fun ha hb => let ⟨c, hc, run⟩ := T.union ha hb; ⟨c, hc, fun m hm => run m (by omega)⟩,
      fun _ _ h => absurd h noNil, fun _ _ h => absurd h noNil⟩
  have dm := domOkP ops dops fops T.none T.tail (below_down U S₀)
  have ops3 := ops.mono (Nat.le_add_right Kd 3)
  have dops3 := dops.mono (Nat.le_add_right Kd 3)
  have jops3 := jops.mono (Nat.le_add_right Kd 3)
  have fops3 := fops.mono (Nat.le_add_right Kd 3)
  -- Fields decide their emptiness and disjointness at `S₀`.
  have fEmpty : ∀ name x, FU E U G name x →
      BoolAt (Kd + 8) (fun m => Elixir.Module.Types.Descr.«empty_key?/3» (D m) (.atom name) x (.map S₀)) :=
    fun name x hx => nfield_emptyP ops3 dops3 jops3 jops (Nat.le_refl _) fops3 dm T.none T.tail hx.1 S₀
      (fieldKeys_below hx.2.1)
  have fDisj : ∀ name x y, (name = "map" ∨ name = "tuple" ∨ name = "list") → FU E U G name x → FU E U G name y →
      BoolAt (Kd + 8) (fun m => Elixir.Module.Types.Descr.«bdd_disjoint?/4» (D m) (.atom name) x y (.map S₀)) :=
    fun name x y nm hx hy => nfield_disjointP ops3 dops3 jops3 jops (Nat.le_refl _) fops3 dm T.none T.tail hx.1 hy.1
      nm S₀ (fieldKeys_below hx.2.1) (fun fr S' put => below_fresh (T.disjKey name x y hx hy nm) fr put)
  -- Emptiness of nested types at `S₀`.
  have emptyMap : ∀ M, NestU E U G M →
      BoolAt (Kd + 8) (fun m => Elixir.Module.Types.Descr.«empty_seen?/2» (D m) (.map M) (.map S₀)) := by
    intro M ⟨nM, kM⟩
    have funB : ∃ fb, ∀ w, mapLookup M (.atom "fun") = some w → ∀ m, Kd + 6 + 2 ≤ m →
        Elixir.Module.Types.Descr.«fun_empty?/2» (D m) w (.map S₀) = .ok (boolAtom fb) := by
      cases h : mapLookup M (.atom "fun") with
      | none => exact ⟨Bool.false, fun w hw => by cases hw⟩
      | some w =>
        rcases nM.fields _ w h with ⟨-, -, -, n, -⟩ | ⟨-, f⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
        · exact absurd rfl n
        · obtain ⟨fb, hfb⟩ := fun_total ops3 dops3 fops3 jops (Nat.le_refl _) dm T.none f S₀
            ((fieldKeys_below (kM _ _ h).1).2 rfl)
          exact ⟨fb, fun w' hw' m hm => by cases hw'; exact hfb m (by omega)⟩
        all_goals simp at e
    have mapB : ∃ mb, ∀ w, mapLookup M (.atom "map") = some w → ∀ m, Kd + 6 + 2 ≤ m →
        Elixir.Module.Types.Descr.«map_empty?/2» (D m) w (.map S₀) = .ok (boolAtom mb) := by
      cases h : mapLookup M (.atom "map") with
      | none => exact ⟨Bool.false, fun w hw => by cases hw⟩
      | some w =>
        rcases nM.fields _ w h with ⟨-, e, -, -, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, f⟩ | ⟨e, -⟩
        · exact absurd rfl e
        · simp at e
        · simp at e
        · obtain ⟨mb, hmb⟩ := map_total ops3 dops3 jops3 S₀ f
            ((fieldKeys_below (kM _ _ h).1).1 (Or.inr (Or.inl rfl)))
          exact ⟨mb, fun w' hw' m hm => by cases hw'; exact hmb m (by omega)⟩
        · simp at e
    exact nest_empty (ops.mono (Nat.le_add_right Kd 6)) (dops.mono (Nat.le_add_right Kd 6)) T.none T.tail nM S₀
      funB mapB (fun name w nm h fr S' put => (fieldKeys_below (kM name w h).1).1
        (by rcases nm with rfl | rfl <;> simp) fr S' put)
  have empty : ∀ a, E a → BoolAt (Kd + 8) (fun m => Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map S₀)) := by
    intro a ha
    rcases T.shape ha with rfl | ⟨M, rfl, nM⟩ | ⟨tr, mU, r, hr, -, run⟩
    · exact ⟨Bool.false, fun m _ => by dsimp only; rw [Elixir.Module.Types.Descr.«empty_seen?/2».eq_def]; rfl⟩
    · exact emptyMap M nM
    · cases seen : seenK S₀ a
      · obtain ⟨S', put⟩ : ∃ S', Erlang.maps.«put/3» a (.atom "true") (.map S₀) = .ok (.map S') := by
          simp [Erlang.maps.«put/3»]
        obtain ⟨b, hb⟩ := (IH S' (put_left mU seen put) r r hr hr).1
        exact ⟨b, fun m hm => by dsimp only; rw [empty_node_fresh _ tr seen put (run m (by omega))]; exact hb m (by omega)⟩
      · exact ⟨Bool.true, fun m _ => by dsimp only; rw [empty_node_seen _ tr seen]; rfl⟩
  -- Unfoldings of element types.
  obtain ⟨T₀, termT, nT⟩ := T.termKeys
  have unfE : ∀ a, E a → ∃ A, (∀ m, K ≤ m → Unf (D m) a A) ∧ NestU E U G A := by
    intro a ha
    rcases T.shape ha with rfl | ⟨M, rfl, nM⟩ | ⟨tr, -, r, -, hr, run⟩
    · exact ⟨T₀, fun m _ => Or.inl ⟨rfl, termT⟩, nT⟩
    · exact ⟨M, fun m _ => Or.inr (Or.inl rfl), nM⟩
    · rcases hr with rfl | ⟨R, rfl, nR⟩
      · exact ⟨T₀, fun m hm => Or.inr (Or.inr ⟨tr, _, run m hm, Or.inl ⟨rfl, termT⟩⟩), nT⟩
      · exact ⟨R, fun m hm => Or.inr (Or.inr ⟨tr, _, run m hm, Or.inr rfl⟩), nR⟩
  have fieldOf : ∀ {A : List (Term × Term)}, NestU E U G A → ∀ e ∈ mapEntries A, ∃ name, e.1 = .atom name ∧
      mapLookup A (.atom name) = some e.2 ∧ FU E U G name e.2 := by
    intro A nA e me
    have hx := mapLookup_of_mem_mapEntries me
    obtain ⟨name, key⟩ := nA.1.atomKey hx
    rw [key] at hx
    exact ⟨name, key, hx, nA.1.fields _ _ hx, nA.2 _ _ hx⟩
  have both : ∀ {A B : List (Term × Term)}, NestU E U G A → NestU E U G B → ∀ e ∈ mapEntries A, ∀ y,
      mapLookup B e.1 = some y → ∃ r, (∀ m, Kd + 8 ≤ m →
        Elixir.Module.Types.Descr.«bare_difference/3» (D m) e.1 e.2 y = .ok r) ∧
        (kept (e.1, r) = Bool.true →
          BoolAt (Kd + 8) (fun m => Elixir.Module.Types.Descr.«empty_key?/3» (D m) e.1 r (.map S₀))) := by
    intro A B nA nB e me y hy
    obtain ⟨name, key, hx, fx⟩ := fieldOf nA e me
    rw [key] at hy ⊢
    obtain ⟨r, run, k⟩ := T.fdiff name e.2 y fx ⟨nB.1.fields _ _ hy, nB.2 _ _ hy⟩
    exact ⟨r, fun m hm => by obtain ⟨n, rfl, -⟩ := succ_of_le (show 1 ≤ m by omega); exact run n,
      fun kk => fEmpty name r (k kk)⟩
  have alone : ∀ {A : List (Term × Term)} (B : List (Term × Term)), NestU E U G A → ∀ e ∈ mapEntries A,
      mapLookup B e.1 = Option.none →
        BoolAt (Kd + 8) (fun m => Elixir.Module.Types.Descr.«empty_key?/3» (D m) e.1 e.2 (.map S₀)) := by
    intro A B nA e me _
    obtain ⟨name, key, -, fx⟩ := fieldOf nA e me
    rw [key]
    exact fEmpty name e.2 fx
  intro a b ha hb
  obtain ⟨A, uA, nA⟩ := unfE a ha
  obtain ⟨B, uB, nB⟩ := unfE b hb
  refine ⟨(empty a ha).mono (by omega), ?_, ?_, ?_⟩
  · -- Subtyping through differences.
    by_cases bt : b = .atom "term"
    · subst bt
      refine ⟨Bool.true, fun m hm => ?_⟩
      dsimp only
      rw [Elixir.Module.Types.Descr.«empty_difference_subtype?/3».eq_def]
      rcases uA m (by omega) with ⟨rfl, -⟩ | rfl | ⟨⟨x, y, z, rfl⟩, -⟩
      · simp [getMapKeys]
      · simp [getMapKeys_single, nA.1.static]
      · simp [getMapKeys]
    · obtain ⟨s, hs⟩ := edsub_maps (Kd + 8) A B (.map S₀) nA.1.static (both nA nB) (alone B nA)
      exact ⟨s, fun m hm => by
        dsimp only
        rw [unf_edsub _ (uA m (by omega)) (uB m (by omega)) bt nA.1.static nB.1.static]
        exact hs m (by omega)⟩
  · obtain ⟨s, hs⟩ := static_sub_maps (Kd + 8) A B (.map S₀) nA.1.static (both nA nB) (alone B nA)
    exact ⟨s, fun m hm => by
      dsimp only
      rw [unf_sub3 _ (uA m (by omega)) (uB m (by omega)) nA.1.static nB.1.static]
      exact hs m (by omega)⟩
  · -- Disjointness: fields of maps, or emptiness of intersections.
    have viaInter : (∀ d, Elixir.Module.Types.Descr.«disjoint_seen?/3» d a b (.map S₀) =
        (Elixir.Module.Types.Descr.«bare_intersection/2» d a b).bind
          fun c => Elixir.Module.Types.Descr.«empty_seen?/2» d c (.map S₀)) →
        BoolAt (Kd + 14) (fun m => Elixir.Module.Types.Descr.«disjoint_seen?/3» (D m) a b (.map S₀)) := by
      intro eq
      obtain ⟨c, hc, rc⟩ := T.inter ha hb
      obtain ⟨e, he⟩ := empty c hc
      exact ⟨e, fun m hm => by dsimp only; rw [eq, rc m (by omega)]; exact he m (by omega)⟩
    by_cases ma : ∃ M, a = .map M
    · obtain ⟨M, rfl⟩ := ma
      by_cases mb : ∃ N, b = .map N
      · obtain ⟨N, rfl⟩ := mb
        have eA : A = M := by
          rcases uA K (Nat.le_refl _) with ⟨e, -⟩ | e | ⟨⟨x, y, z, e⟩, -⟩ <;> first | exact (Term.map.inj e).symm | cases e
        have eB : B = N := by
          rcases uB K (Nat.le_refl _) with ⟨e, -⟩ | e | ⟨⟨x, y, z, e⟩, -⟩ <;> first | exact (Term.map.inj e).symm | cases e
        subst eA eB
        obtain ⟨d, hd⟩ := nondisj_fields (Kd + 8) (FU E U G) A B (.map S₀) nA.1.keys nB.1.keys
          (fun name w h => ⟨nA.1.fields _ _ h, nA.2 _ _ h⟩) (fun name w h => ⟨nB.1.fields _ _ h, nB.2 _ _ h⟩)
          (fun name x y hx hy => by
            obtain ⟨r, run, k⟩ := T.finter name x y hx hy
            exact ⟨r, fun m hm => by obtain ⟨n, rfl, -⟩ := succ_of_le (show 1 ≤ m by omega); exact run n, k⟩)
          fEmpty fDisj
        refine ⟨!d, fun m hm => ?_⟩
        have e := hd m (by omega)
        dsimp only at e ⊢
        rw [disj_seen_maps _ _ _ _ nA.1.static nB.1.static, e]
        cases d <;> rfl
      · exact viaInter fun d => disj_seen_nonmap_r d _ _ fun X h => mb ⟨X, h⟩
    · exact viaInter fun d => disj_seen_nonmap_l d _ _ fun X h => ma ⟨X, h⟩


theorem left_le_length (U : List Term) (S : List (Term × Term)) : left U S ≤ U.length :=
  List.countP_le_length

/-- Termination: element types over a finite universe of keys decide emptiness, subtyping, and disjointness at every
seen set, at every call depth from `K + 14 * (|U| + 1)`. -/
theorem good_all {E : Term → Prop} {U : List Term} {G : String → Term → Prop} {K : Nat} (T : TotOk E U G K) (S : List (Term × Term)) :
    Good E (K + 14 * (U.length + 1)) S := by
  suffices h : ∀ n S, left U S ≤ n → Good E (K + 14 * (n + 1)) S from
    (h _ S (left_le_length U S)).mono (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro S hS
    exact good_step T (Nat.le_refl K) S fun S' h => absurd h (by omega)
  | succ n ih =>
    intro S hS
    have := good_step T (Kd := K + 14 * (n + 1)) (by omega) S fun S' h => ih S' (by omega)
    exact this.mono (by omega)

/-- Element types over a finite universe of keys decide their emptiness at every seen set. -/
theorem totOk_elemOk {E : Term → Prop} {U : List Term} {G : String → Term → Prop} {K : Nat} (T : TotOk E U G K) :
    ElemOk E (K + 14 * (U.length + 1)) ∧ ElemDisj E (K + 14 * (U.length + 1)) := by
  have g := good_all T
  refine ⟨⟨T.term, fun ha hb => let ⟨c, hc, run⟩ := T.inter ha hb; ⟨c, hc, fun m hm => run m (by omega)⟩,
    fun ha S _ => (g S _ _ ha ha).1, T.none, by have := T.pos; omega,
    fun ha hb S _ => (g S _ _ ha hb).2.1, fun ha hb S _ => (g S _ _ ha hb).2.2.1⟩,
    ⟨fun ha hb S _ => (g S _ _ ha hb).2.2.2.mono (by omega)⟩⟩

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The element types of a recursive group over a finite universe of keys: BDDs whose literals lie in a list `L` and
whose node hashes lie in `(-N, N)`, so they are among `bdds N L`. -/

theorem hashB_leaf {N : Nat} {k : Int} {x y : Term} : HashB N (.tuple #[.integer k, x, y]) := by
  unfold HashB; trivial

theorem hashB_atom {N : Nat} {s : String} : HashB N (.atom s) := by
  unfold HashB; trivial

/-- BDDs under the deep invariant have literals satisfying `Lf` and bounded node hashes. -/
theorem bdd_of_hashD {N : Nat} {Lf : Term → Prop} {ok : Term → Prop} {b : Term} (wb : Bdd ok b) :
    HashD N Lf b → Bdd Lf b ∧ HashB N b := by
  refine Bdd.induction (P := fun _ b => HashD N Lf b → Bdd Lf b ∧ HashB N b) ?_ ?_ ?_ ?_ ok b wb
  · intro _ _; exact ⟨Bdd.top, hashB_atom⟩
  · intro _ _; exact ⟨Bdd.bot, hashB_atom⟩
  · intro _ k x y _ h
    exact ⟨Bdd.leaf_iff.mpr ((hashD_tuple3.mp h).2.2.2 k rfl), hashB_leaf⟩
  · intro ok' h lit c u d il _ wc wu wd ic iu id hd
    obtain ⟨hh, hl, hc, hu, hd'⟩ := hashD_tuple5.mp hd
    obtain ⟨k, x, y, rfl⟩ := il
    have lf := (hashD_tuple3.mp hl).2.2.2 k rfl
    obtain ⟨bc, hbc⟩ := ic hc
    obtain ⟨bu, hbu⟩ := iu hu
    obtain ⟨bd, hbd⟩ := id hd'
    have above : ∀ {z}, Bdd Lf z → Bdd (Above ok' (.tuple #[.integer k, x, y])) z →
        Bdd (Above Lf (.tuple #[.integer k, x, y])) z := fun hz az => (Bdd.and hz az).mono fun t h => ⟨h.1, h.2.2⟩
    exact ⟨Bdd.node_iff.mpr ⟨⟨k, x, y, rfl⟩, lf, above bc wc, above bu wu, above bd wd⟩,
      hashB_node.mpr ⟨hh, hbc, hbu, hbd⟩⟩

/-- BDDs under the deep invariant with literals in `L` are among `bdds N L`. -/
theorem mem_bdds_of_hashD {N : Nat} {L : List Term} {ok : Term → Prop} {b : Term} (wb : Bdd ok b)
    (hb : HashD N (· ∈ L) b) : b ∈ bdds N L :=
  let ⟨bl, hbb⟩ := bdd_of_hashD wb hb
  mem_bdds bl L (fun _ h => h) hbb

theorem natAbs_of_mem_ints {N : Nat} {h : Int} (m : h ∈ ints N) : h.natAbs < N := by
  simp only [ints, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_nil_iff, or_false] at m
  obtain ⟨i, hi, e | e⟩ := m <;> subst e <;> omega

/-- The BDDs of `bdds N L` keep the deep invariant when the literals of `L` do. -/
theorem hashD_of_mem_bddsF {N : Nat} {L₀ : List Term} (hL : ∀ t ∈ L₀, HashD N (· ∈ L₀) t) :
    ∀ (n : Nat) (L : List Term), (∀ t ∈ L, t ∈ L₀) → ∀ b ∈ bddsF N n L, HashD N (· ∈ L₀) b := by
  intro n
  induction n with
  | zero => intro L _ b mb; simp [bddsF] at mb; rcases mb with rfl | rfl <;> exact .atom _
  | succ n ih =>
    intro L sub b mb
    simp only [bddsF, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map] at mb
    rcases mb with rfl | rfl | ml | ⟨lit, ml, h, mh, c, mc, u, mu, d, md, rfl⟩
    · exact .atom _
    · exact .atom _
    · exact hL b (sub b ml)
    · have sub' : ∀ t ∈ L.filter (fun t => decide (compare (fuel lit t) lit t = .lt)), t ∈ L₀ :=
        fun t mt => sub t (List.mem_filter.mp mt).1
      exact hashD_tuple5.mpr ⟨natAbs_of_mem_ints mh, hL lit (sub lit ml), ih _ sub' c mc, ih _ sub' u mu,
        ih _ sub' d md⟩

theorem hashD_of_mem_bdds {N : Nat} {L : List Term} (hL : ∀ t ∈ L, HashD N (· ∈ L) t) {b : Term}
    (mb : b ∈ bdds N L) : HashD N (· ∈ L) b :=
  hashD_of_mem_bddsF hL L.length L (fun _ h => h) b mb


/-! The universe of keys of a group: its nodes, and the keys emptiness walks put for BDDs of `bdds N L`. -/

def walkKinds : List String := ["tuple", "map", "list"]

def univ (Nd L : List Term) (N : Nat) : List Term :=
  Nd ++ (walkKinds.flatMap fun k => (bdds N L).map fun b => .cons (.atom k) b) ++
    ((ints N).flatMap fun i => (bdds N L).map fun b => .cons (.integer i) b) ++
    (walkKinds.flatMap fun k => (bdds N L).flatMap fun x => (bdds N L).map fun y =>
      .cons (.tuple #[.atom "disjoint", .atom k]) (.cons x y))

theorem univ_node {Nd L : List Term} {N : Nat} {n : Term} (h : n ∈ Nd) : n ∈ univ Nd L N := by
  simp [univ, h]

theorem univ_kind {Nd L : List Term} {N : Nat} {name : String} {b : Term}
    (nm : name = "tuple" ∨ name = "map" ∨ name = "list") (mb : b ∈ bdds N L) :
    .cons (.atom name) b ∈ univ Nd L N := by
  simp only [univ, List.mem_append, List.mem_flatMap, List.mem_map]
  exact Or.inl (Or.inl (Or.inr ⟨name, by rcases nm with rfl | rfl | rfl <;> simp [walkKinds], b, mb, rfl⟩))

theorem univ_arity {Nd L : List Term} {N : Nat} {i : Int} {b : Term} (hi : i.natAbs < N) (mb : b ∈ bdds N L) :
    .cons (.integer i) b ∈ univ Nd L N := by
  simp only [univ, List.mem_append, List.mem_flatMap, List.mem_map]
  exact Or.inl (Or.inr ⟨i, mem_ints hi, b, mb, rfl⟩)

theorem univ_disj {Nd L : List Term} {N : Nat} {name : String} {x y : Term}
    (nm : name = "map" ∨ name = "tuple" ∨ name = "list") (mx : x ∈ bdds N L) (my : y ∈ bdds N L) :
    .cons (.tuple #[.atom "disjoint", .atom name]) (.cons x y) ∈ univ Nd L N := by
  simp only [univ, List.mem_append, List.mem_flatMap, List.mem_map]
  exact Or.inr ⟨name, by rcases nm with rfl | rfl | rfl <;> simp [walkKinds], x, mx, y, my, rfl⟩

theorem integer_compareExact_eq (a : Term) (n : Int) :
    compareExact (fuel (.integer n) a) (.integer n) a = .eq ↔ a = .integer n := by
  constructor
  · intro h
    exact (compareExact_eq_integer a n).mp (compareExact_eq_symm h)
  · rintro rfl; exact compareExact_self _

/-- BDDs other than the top and bottom ones have a literal. -/
theorem bdd_lit {ok : Term → Prop} {b : Term} (wb : Bdd ok b) (nt : b ≠ .atom "bdd_top") (nb : b ≠ .atom "bdd_bot") :
    ∃ t, ok t := by
  rcases wb.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h, lit, c, u, d, rfl⟩
  · exact absurd rfl nt
  · exact absurd rfl nb
  · exact ⟨_, Bdd.leaf_iff.mp wb⟩
  · exact ⟨_, (Bdd.node_iff.mp wb).2.1⟩

theorem field_bdds {E : Term → Prop} {L : List Term} {N : Nat} {name : String} {x : Term}
    (hx : NField E name x) (nm : name = "tuple" ∨ name = "map" ∨ name = "list") (hd : HashD N (· ∈ L) x) :
    x ∈ bdds N L := by
  have oleaf : ∀ {ok : Term → Prop} {w : Term}, OField ok w → ∃ ok' : Term → Prop, Bdd ok' w := by
    intro ok w f
    rcases f with ⟨k, rfl⟩ | wb
    · exact ⟨fun _ => True, Bdd.leaf_iff.mpr trivial⟩
    · exact ⟨ok, wb⟩
  rcases hx with ⟨nt, nm', nl, -, -⟩ | ⟨rfl, -⟩ | ⟨rfl, fx⟩ | ⟨rfl, fx⟩ | ⟨rfl, fx⟩
  · rcases nm with rfl | rfl | rfl <;> simp_all
  · simp at nm
  · obtain ⟨ok', w⟩ := oleaf fx; exact mem_bdds_of_hashD w hd
  · obtain ⟨ok', w⟩ := oleaf fx; exact mem_bdds_of_hashD w hd
  · exact mem_bdds_of_hashD fx hd

/-- Fields of nested types under the deep invariant put keys of the universe. -/
theorem fieldKeys_of {E : Term → Prop} {Nd L : List Term} {N : Nat} {name : String} {x : Term}
    (hx : NField E name x) (hd : HashD N (· ∈ L) x) : FieldKeys (univ Nd L N) name x := by
  have oleaf : ∀ {ok : Term → Prop} {w : Term}, OField ok w → ∃ ok' : Term → Prop, Bdd ok' w := by
    intro ok w f
    rcases f with ⟨k, rfl⟩ | wb
    · exact ⟨fun _ => True, Bdd.leaf_iff.mpr trivial⟩
    · exact ⟨ok, wb⟩
  refine ⟨fun nm => univ_kind nm ?_, fun nf k b ⟨R, ex, look, nt, nb⟩ => ?_⟩
  · rcases hx with ⟨nt, nm', nl, -, -⟩ | ⟨rfl, -⟩ | ⟨rfl, fx⟩ | ⟨rfl, fx⟩ | ⟨rfl, fx⟩
    · rcases nm with rfl | rfl | rfl <;> simp_all
    · simp at nm
    · obtain ⟨ok', w⟩ := oleaf fx; exact mem_bdds_of_hashD w hd
    · obtain ⟨ok', w⟩ := oleaf fx; exact mem_bdds_of_hashD w hd
    · exact mem_bdds_of_hashD fx hd
  · subst ex
    have hR := hashD_map.mp (hashD_tuple2.mp hd).2
    have hb : HashD N (· ∈ L) b := hashD_mapLookup hR look
    rcases hx with ⟨-, -, -, nf', -⟩ | ⟨-, pos, R', e, bR⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
    · exact absurd nf nf'
    · cases pos <;> simp at e
      subst e
      have wb := bR k b look
      obtain ⟨t, n, rfl, -⟩ := bdd_lit wb nt nb
      obtain ⟨en, me, ce⟩ := (mapLookup_isSome R (.integer n)).mp (by rw [look]; rfl)
      have ke := (integer_compareExact_eq _ _).mp ce
      exact univ_arity ((hR en me).2.2 n ke) (mem_bdds_of_hashD wb hb)
    all_goals subst nf; simp at e


/-! The operations on nodes are the operations on what they unfold to. -/

theorem triple_ne_none {x y z : Term} :
    Term.compare (Term.fuel (.tuple #[x, y, z]) (.map [])) (.tuple #[x, y, z]) (.map []) ≠ .eq := by
  rw [Term.compare_step]; simp [Compare.compareStep]

theorem unf_inter (d : Dispatcher) {a b : Term} {A B : List (Term × Term)} (ha : Unf d a A) (hb : Unf d b B)
    (na : a ≠ .atom "term") (nb : b ≠ .atom "term") :
    Elixir.Module.Types.Descr.«bare_intersection/2» d a b =
      Elixir.Module.Types.Descr.«bare_intersection/2» d (.map A) (.map B) := by
  rw [Elixir.Module.Types.Descr.«bare_intersection/2».eq_def, Elixir.Module.Types.Descr.«bare_intersection/2».eq_def]
  rcases ha with ⟨rfl, ta⟩ | rfl | ⟨⟨x, y, z, rfl⟩, r, ra, ⟨rfl, ta⟩ | rfl⟩
  · exact absurd rfl na
  all_goals
    rcases hb with ⟨rfl, tb⟩ | rfl | ⟨⟨x', y', z', rfl⟩, r', rb, ⟨rfl, tb⟩ | rfl⟩
    · exact absurd rfl nb
    all_goals (try (have e := ta.symm.trans tb; simp only [Except.ok.injEq, Term.map.injEq] at e; subst e))
    all_goals simp [*, unfold_map, unfold_term]

theorem unf_union (d : Dispatcher) {a b : Term} {A B : List (Term × Term)} (ha : Unf d a A) (hb : Unf d b B)
    (na : a ≠ .atom "term") (nb : b ≠ .atom "term") (ea : a ≠ .map []) (eb : b ≠ .map []) (nA : A ≠ [])
    (nB : B ≠ []) :
    Elixir.Module.Types.Descr.«bare_union/2» d a b = Elixir.Module.Types.Descr.«bare_union/2» d (.map A) (.map B) := by
  have hA := map_ne_none nA
  have hB := map_ne_none nB
  rw [Elixir.Module.Types.Descr.«bare_union/2».eq_def, Elixir.Module.Types.Descr.«bare_union/2».eq_def]
  rcases ha with ⟨rfl, ta⟩ | rfl | ⟨⟨x, y, z, rfl⟩, r, ra, ⟨rfl, ta⟩ | rfl⟩
  · exact absurd rfl na
  all_goals
    rcases hb with ⟨rfl, tb⟩ | rfl | ⟨⟨x', y', z', rfl⟩, r', rb, ⟨rfl, tb⟩ | rfl⟩
    · exact absurd rfl nb
    all_goals (try (have e := ta.symm.trans tb; simp only [Except.ok.injEq, Term.map.injEq] at e; subst e))
    all_goals simp [*, unfold_map, unfold_term, Erlang.erlang.«==/2», Lynx.Except.guard, triple_ne_none]

theorem unf_diff (d : Dispatcher) {a b : Term} {A B : List (Term × Term)} (ha : Unf d a A) (hb : Unf d b B)
    (na : a ≠ .atom "term") (nb : b ≠ .atom "term") (eb : b ≠ .map []) (nB : B ≠ []) :
    Elixir.Module.Types.Descr.«bare_difference/2» d a b =
      Elixir.Module.Types.Descr.«bare_difference/2» d (.map A) (.map B) := by
  have hB := map_ne_none nB
  rw [Elixir.Module.Types.Descr.«bare_difference/2».eq_def, Elixir.Module.Types.Descr.«bare_difference/2».eq_def]
  rcases ha with ⟨rfl, ta⟩ | rfl | ⟨⟨x, y, z, rfl⟩, r, ra, ⟨rfl, ta⟩ | rfl⟩
  · exact absurd rfl na
  all_goals
    rcases hb with ⟨rfl, tb⟩ | rfl | ⟨⟨x', y', z', rfl⟩, r', rb, ⟨rfl, tb⟩ | rfl⟩
    · exact absurd rfl nb
    all_goals (try (have e := ta.symm.trans tb; simp only [Except.ok.injEq, Term.map.injEq] at e; subst e))
    all_goals simp [*, unfold_map, unfold_term, Erlang.erlang.«==/2», Lynx.Except.guard, triple_ne_none]


/-! Monotonicity of nested fields in their element types. -/

section
variable {E E' : Term → Prop} (h : ∀ e, E e → E' e)
include h

theorem mapTag_mono {t : Term} (ht : MapTag E t) : MapTag E' t := by
  rcases ht with e | e | ⟨dl, e, hl⟩
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr ⟨dl, e, fun x mx => h _ (hl x mx)⟩)

theorem NField.mono {name : String} {w : Term} (hw : NField E name w) : NField E' name w := by
  rcases hw with b | ⟨e, pos, R, ew, bR⟩ | ⟨e, f⟩ | ⟨e, f⟩ | ⟨e, f⟩
  · exact Or.inl b
  · refine Or.inr (Or.inl ⟨e, pos, R, ew, fun q v hv => (bR q v hv).mono fun t ⟨n, eq, k, args, ret, et, len, ha, hr⟩ =>
      ⟨n, eq, k, args, ret, et, len, fun a ma => h _ (ha a ma), h _ hr⟩⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨e, ?_⟩))
    rcases f with top | wb
    · exact Or.inl top
    · exact Or.inr (wb.mono fun t ⟨⟨k, tag, l, et, g, hl⟩, nt⟩ => ⟨⟨k, tag, l, et, g, fun x mx => h _ (hl x mx)⟩, nt⟩)
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨e, ?_⟩)))
    rcases f with top | wb
    · exact Or.inl top
    · exact Or.inr (wb.mono fun t ⟨⟨k, tag, l, et, g, hl⟩, nt⟩ =>
        ⟨⟨k, tag, l, et, mapTag_mono h g, fun x mx => fieldValue_mono h (hl x mx)⟩, nt⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e, f.mono fun t ⟨k, a, b, et, ha, hb⟩ => ⟨k, a, b, et, h _ ha, h _ hb⟩⟩)))

theorem NestFields.mono {M : List (Term × Term)} (nM : NestFields E M) : NestFields E' M :=
  ⟨nM.keys, fun name w hw => NField.mono h (nM.fields name w hw)⟩

end


/-! The element types of a group: the top type, its nodes, and nested types over basic types and its nodes, under
the deep invariant for its literals `L` and bound `N`. -/

/-- Elements of literals: basic types and nodes. -/
def E0 (Nd L : List Term) (N : Nat) (e : Term) : Prop := HashD N (· ∈ L) e ∧ (ElemTerm e ∨ e ∈ Nd)

/-- Element types of the walks. -/
def EL (Nd L : List Term) (N : Nat) (x : Term) : Prop :=
  HashD N (· ∈ L) x ∧ (x = .atom "term" ∨ x ∈ Nd ∨ ∃ M, x = .map M ∧ NestFields (E0 Nd L N) M)

/-- What the termination of a group needs: bounds, literals closed under the deep invariant, the top types under it,
and nodes that expand at every call depth from 3 to the top type or to nested types. -/
structure GroupOk (Nd L : List Term) (N K : Nat) : Prop where
  hN : 2 ^ 32 ≤ N
  hK : 3 ≤ K
  lits : ∀ t ∈ L, HashD N (· ∈ L) t
  leaf : ∀ v, Elixir.Module.Types.Descr.«bdd_leaf_new/2» (.atom "open") (Term.list [.atom "term"]) = .ok v → v ∈ L
  term : ∀ T, Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T) → HashD N (· ∈ L) (.map T)
  tail : ∀ T, (∀ d, Elixir.Module.Types.Descr.«list_tail_unfold/1» d (.atom "term") = .ok (.map T)) →
    HashD N (· ∈ L) (.map T)
  nodes : ∀ n ∈ Nd, IsTriple n ∧ StaticG n ∧ HashD N (· ∈ L) n ∧ ∃ r, (∀ m, 3 ≤ m →
    Elixir.Module.Types.Descr.«expand_node/1» (D m) n = .ok r) ∧ HashD N (· ∈ L) r ∧
    (r = .atom "term" ∨ ∃ R, r = .map R ∧ NestFields (E0 Nd L N) R)


theorem union_any_term (d : Dispatcher) (a : Term) :
    Elixir.Module.Types.Descr.«bare_union/2» d a (.atom "term") = .ok (.atom "term") := by
  unfold Elixir.Module.Types.Descr.«bare_union/2»; split <;> simp_all

theorem union_none_l (d : Dispatcher) {b : Term} (nb : b ≠ .atom "term") :
    Elixir.Module.Types.Descr.«bare_union/2» d (.map []) b = .ok b := by
  unfold Elixir.Module.Types.Descr.«bare_union/2»
  split
  · simp_all
  · simp_all
  · simp [Erlang.erlang.«==/2», Lynx.Except.guard]

theorem union_none_r (d : Dispatcher) {a : Term} (na : a ≠ .atom "term")
    (ne : Term.compare (Term.fuel a (.map [])) a (.map []) ≠ .eq) :
    Elixir.Module.Types.Descr.«bare_union/2» d a (.map []) = .ok a := by
  unfold Elixir.Module.Types.Descr.«bare_union/2»
  split
  · simp_all
  · simp_all
  · simp [Erlang.erlang.«==/2», Lynx.Except.guard, ne]

theorem diff_none_r (d : Dispatcher) (a : Term) :
    Elixir.Module.Types.Descr.«bare_difference/2» d a (.map []) = .ok a := by
  unfold Elixir.Module.Types.Descr.«bare_difference/2»
  simp [Erlang.erlang.«==/2», Lynx.Except.guard]

theorem unf_diff_term (d : Dispatcher) {b : Term} {B : List (Term × Term)} (hb : Unf d b B)
    (nb : b ≠ .atom "term") (nB : B ≠ []) :
    Elixir.Module.Types.Descr.«bare_difference/2» d (.atom "term") b =
      Elixir.Module.Types.Descr.«bare_difference/2» d (.atom "term") (.map B) := by
  have hB := map_ne_none nB
  rw [Elixir.Module.Types.Descr.«bare_difference/2».eq_def, Elixir.Module.Types.Descr.«bare_difference/2».eq_def]
  rcases hb with ⟨rfl, tb⟩ | rfl | ⟨⟨x', y', z', rfl⟩, r', rb, ⟨rfl, tb⟩ | rfl⟩
  · exact absurd rfl nb
  all_goals simp [*, unfold_map, unfold_term, Erlang.erlang.«==/2», Lynx.Except.guard, triple_ne_none]

theorem diff_term_dyn (d : Dispatcher) {T B : List (Term × Term)}
    (term : Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T)) (nB : B ≠ [])
    (sB : mapLookup B (.atom "dynamic") = Option.none) :
    Elixir.Module.Types.Descr.«bare_difference/2» d (.atom "term") (.map B) =
      Elixir.Module.Types.Descr.«dynamic_difference/3» d (.map T) (.map B)
        (.function false "Elixir.Module.Types.Descr" "bare_difference" 3 #[]) := by
  have hB := map_ne_none nB
  rw [Elixir.Module.Types.Descr.«bare_difference/2».eq_def]
  simp [Erlang.erlang.«==/2», Lynx.Except.guard, hB, unfold_map, Lynx.Except.orElse, isMember, static_map sB]
  rw [Elixir.Module.Types.Descr.«dynamic_difference/3».eq_def, Elixir.Module.Types.Descr.«dynamic_difference/3».eq_def]
  simp [Erlang.erlang.«==/2», Lynx.Except.guard, hB, term]


theorem unf_union_merge (d : Dispatcher) {a b : Term} {A B : List (Term × Term)} (ha : Unf d a A) (hb : Unf d b B)
    (na : a ≠ .atom "term") (nb : b ≠ .atom "term") (ea : a ≠ .map []) (eb : b ≠ .map [])
    (ca : Term.compare (Term.fuel a (.map [])) a (.map []) ≠ .eq)
    (cb : Term.compare (Term.fuel b (.map [])) b (.map []) ≠ .eq)
    (sA : mapLookup A (.atom "dynamic") = Option.none) (sB : mapLookup B (.atom "dynamic") = Option.none) :
    Elixir.Module.Types.Descr.«bare_union/2» d a b =
      Erlang.maps.«merge_with/3» d (.function false "Elixir.Module.Types.Descr" "bare_union" 3 #[]) (.map A) (.map B) := by
  rw [Elixir.Module.Types.Descr.«bare_union/2».eq_def]
  rcases ha with ⟨rfl, ta⟩ | rfl | ⟨⟨x, y, z, rfl⟩, r, ra, ⟨rfl, ta⟩ | rfl⟩
  · exact absurd rfl na
  all_goals
    rcases hb with ⟨rfl, tb⟩ | rfl | ⟨⟨x', y', z', rfl⟩, r', rb, ⟨rfl, tb⟩ | rfl⟩
    · exact absurd rfl nb
    all_goals (try (have e := ta.symm.trans tb; simp only [Except.ok.injEq, Term.map.injEq] at e; subst e))
    all_goals simp [*, unfold_map, unfold_term, Erlang.erlang.«==/2», Lynx.Except.guard, getMapKeys_single,
      Elixir.Module.Types.Descr.«symmetrical_merge/3»]

theorem NestFields.congr {E : Term → Prop} {X Y : List (Term × Term)} (nY : NestFields E Y)
    (h : ∀ q, mapLookup X q = mapLookup Y q) : NestFields E X :=
  ⟨fun q hq => nY.keys q (by rw [← h]; exact hq), fun name w hw => nY.fields name w (by rw [← h]; exact hw)⟩

theorem mergeList_nil_lookup (g : Term → Term → Term → Term) (B : List (Term × Term)) (q : Term) :
    mapLookup (mergeList g [] B) q = mapLookup B q := by
  simp only [mergeList, mapLookup_mapPutAll_reverse, List.append_nil]
  rw [List.map_congr_left (g := id) (fun e _ => by simp [mapLookup]), List.map_id, mapLookup_mapEntries]

theorem mergeList_nil_right (g : Term → Term → Term → Term) (A : List (Term × Term)) : mergeList g A [] = A := by
  simp [mergeList, mapPutAll]

theorem diff_empty_unf (d : Dispatcher) {a b : Term} {A : List (Term × Term)} (ha : Unf d a A) (hb : Unf d b [])
    (na : a ≠ .atom "term") (nb : b ≠ .atom "term") (eb : b ≠ .map []) (sA : mapLookup A (.atom "dynamic") = Option.none) :
    Elixir.Module.Types.Descr.«bare_difference/2» d a b = .ok (.map A) := by
  rw [Elixir.Module.Types.Descr.«bare_difference/2».eq_def]
  rcases ha with ⟨rfl, ta⟩ | rfl | ⟨⟨x, y, z, rfl⟩, r, ra, ⟨rfl, ta⟩ | rfl⟩
  · exact absurd rfl na
  all_goals
    rcases hb with ⟨rfl, tb⟩ | rfl | ⟨⟨x', y', z', rfl⟩, r', rb, ⟨rfl, tb⟩ | rfl⟩
    · exact absurd rfl nb
    all_goals first
      | exact absurd rfl eb
      | (have := term_basic tb; simp [bits, mapLookup] at this)
      | (simp [*, unfold_map, unfold_term, Erlang.erlang.«==/2», Lynx.Except.guard, triple_ne_none, static_map sA, static_map (show mapLookup ([] : List (Term × Term)) (.atom "dynamic") = Option.none from rfl),
           Lynx.Except.orElse, isMember]
         rw [Elixir.Module.Types.Descr.«dynamic_difference/3».eq_def]
         simp [Erlang.erlang.«==/2», Lynx.Except.guard])

theorem diff_term_empty (d : Dispatcher) {b : Term} (hb : Unf d b []) (nb : b ≠ .atom "term") (eb : b ≠ .map []) :
    Elixir.Module.Types.Descr.«bare_difference/2» d (.atom "term") b = .ok (.atom "term") := by
  rw [Elixir.Module.Types.Descr.«bare_difference/2».eq_def]
  rcases hb with ⟨rfl, tb⟩ | rfl | ⟨⟨x', y', z', rfl⟩, r', rb, ⟨rfl, tb⟩ | rfl⟩
  · exact absurd rfl nb
  · exact absurd rfl eb
  · have := term_basic tb; simp [bits, mapLookup] at this
  · simp [*, unfold_map, Erlang.erlang.«==/2», Lynx.Except.guard, triple_ne_none, Lynx.Except.orElse, isMember,
      static_map (show mapLookup ([] : List (Term × Term)) (.atom "dynamic") = Option.none from rfl)]
    rw [Elixir.Module.Types.Descr.«dynamic_difference/3».eq_def]
    simp [Erlang.erlang.«==/2», Lynx.Except.guard]

section
variable {Nd L : List Term} {N K : Nat} (g : GroupOk Nd L N K)
include g

theorem e0_term : E0 Nd L N (.atom "term") := ⟨.atom _, Or.inl (Or.inl rfl)⟩

theorem elT : EL Nd L N (.atom "term") := ⟨.atom _, Or.inl rfl⟩

theorem e0_el {e : Term} (h : E0 Nd L N e) : EL Nd L N e := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with (rfl | ⟨X, rfl, v⟩) | mn
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨X, rfl, Basic.nest (e0_term g) (Valid.basic v).1⟩)
  · exact Or.inr (Or.inl mn)

theorem nest_el {M : List (Term × Term)} (n : NestFields (E0 Nd L N) M) : NestFields (EL Nd L N) M :=
  NestFields.mono (fun _ h => e0_el g h) n

/-- Unfoldings of element types other than the top type: nested types under the deep invariant. -/
theorem unfEL {a : Term} (ha : EL Nd L N a) (nt : a ≠ .atom "term") :
    ∃ A, (∀ m, 3 ≤ m → Unf (D m) a A) ∧ NestFields (E0 Nd L N) A ∧ HashD N (· ∈ L) (.map A) := by
  obtain ⟨T, term, -⟩ := unfolded_term_fields
  rcases ha with ⟨hd, rfl | mn | ⟨M, rfl, nM⟩⟩
  · exact absurd rfl nt
  · obtain ⟨tr, -, -, r, run, hr, rr⟩ := g.nodes a mn
    rcases rr with rfl | ⟨R, rfl, nfR⟩
    · exact ⟨T, fun m hm => Or.inr (Or.inr ⟨tr, _, run m hm, Or.inl ⟨rfl, term⟩⟩),
        Basic.nest (e0_term g) (term_basic term).1, g.term T term⟩
    · exact ⟨R, fun m hm => Or.inr (Or.inr ⟨tr, _, run m hm, Or.inr rfl⟩), nfR, hr⟩
  · exact ⟨M, fun m _ => Or.inr (Or.inl rfl), nM, hd⟩

theorem el_map {C : List (Term × Term)} (nC : NestFields (E0 Nd L N) C) (hC : HashD N (· ∈ L) (.map C)) :
    EL Nd L N (.map C) := ⟨hC, Or.inr (Or.inr ⟨C, rfl, nC⟩)⟩

theorem el_inter {a b : Term} (ha : EL Nd L N a) (hb : EL Nd L N b) : ∃ c, EL Nd L N c ∧ ∀ m, K ≤ m →
    Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c := by
  by_cases ta : a = .atom "term"
  · subst ta
    exact ⟨b, hb, fun m _ => by unfold Elixir.Module.Types.Descr.«bare_intersection/2»; rfl⟩
  by_cases tb : b = .atom "term"
  · subst tb
    exact ⟨a, ha, fun m _ => inter_term_right _ _⟩
  obtain ⟨A, uA, nA, hA⟩ := unfEL g ha ta
  obtain ⟨B, uB, nB, hB⟩ := unfEL g hb tb
  obtain ⟨C, run, nC, -⟩ := nest_inter A B nA nB
  refine ⟨_, el_map g nC (retD_iff.mp (bare_maps_hashD g.hN g.leaf K hA hB).2.1 _ ?_), fun m hm => ?_⟩
  · have := g.hK; exact run K (by omega)
  · rw [unf_inter _ (uA m (by have := g.hK; omega)) (uB m (by have := g.hK; omega)) ta tb]; exact run m (by have := g.hK; omega)


theorem el_none : EL Nd L N (.map []) :=
  ⟨hashD_map.mpr fun e me => by simp at me,
    Or.inr (Or.inr ⟨[], rfl, ⟨fun q h => by simp [mapLookup] at h, fun name w h => by simp [mapLookup] at h⟩⟩)⟩

theorem el_ne_none {a : Term} (ha : EL Nd L N a) (nt : a ≠ .atom "term") (ne : a ≠ .map []) :
    Term.compare (Term.fuel a (.map [])) a (.map []) ≠ .eq := by
  rcases ha with ⟨-, rfl | mn | ⟨M, rfl, -⟩⟩
  · exact absurd rfl nt
  · obtain ⟨⟨x, y, z, rfl⟩, -⟩ := g.nodes a mn; exact triple_ne_none
  · exact map_ne_none fun e => ne (by rw [e])

theorem el_union {a b : Term} (ha : EL Nd L N a) (hb : EL Nd L N b) : ∃ c, EL Nd L N c ∧ ∀ m, K ≤ m →
    Elixir.Module.Types.Descr.«bare_union/2» (D m) a b = .ok c := by
  by_cases ta : a = .atom "term"
  · subst ta; exact ⟨_, elT g, fun m _ => union_term_l _ _⟩
  by_cases tb : b = .atom "term"
  · subst tb; exact ⟨_, elT g, fun m _ => union_any_term _ _⟩
  by_cases ea : a = .map []
  · subst ea; exact ⟨b, hb, fun m _ => union_none_l _ tb⟩
  by_cases eb : b = .map []
  · subst eb; exact ⟨a, ha, fun m _ => union_none_r _ ta (el_ne_none g ha ta ea)⟩
  obtain ⟨A, uA, nA, hA⟩ := unfEL g ha ta
  obtain ⟨B, uB, nB, hB⟩ := unfEL g hb tb
  have hK := g.hK
  by_cases ne : A ≠ [] ∧ B ≠ []
  · obtain ⟨C, run, nC, -⟩ := nest_union A B nA nB
    refine ⟨_, el_map g nC (retD_iff.mp (bare_maps_hashD g.hN g.leaf K hA hB).1 _ (run K (by omega))), fun m hm => ?_⟩
    rw [unf_union _ (uA m (by omega)) (uB m (by omega)) ta tb ea eb ne.1 ne.2]; exact run m (by omega)
  · have eAB : A = [] ∨ B = [] := by
      by_cases hA0 : A = []
      · exact Or.inl hA0
      · exact Or.inr (Classical.byContradiction fun hB0 => ne ⟨hA0, hB0⟩)
    have mrun : ∀ m, (Erlang.maps.«merge_with/3» (D m) (.function false "Elixir.Module.Types.Descr" "bare_union" 3 #[])
        (.map A) (.map B) : Except Exception Term) = .ok (.map (mergeList (fun _ _ _ => .nil) A B)) := fun m =>
      merge_with_eq _ _ _ _ A B _ (fun e me v hv => by
        rcases eAB with h | h
        · subst h; simp [mapLookup] at hv
        · subst h; simp at me)
    have hC := retD_iff.mp (RetD.mergeWith (cb_union g.hN g.leaf K) hA hB) _ (mrun K)
    refine ⟨_, ⟨hC, Or.inr (Or.inr ⟨_, rfl, ?_⟩)⟩, fun m hm => ?_⟩
    · rcases eAB with h | h
      · subst h
        exact NestFields.congr nB (mergeList_nil_lookup _ B)
      · subst h
        rw [mergeList_nil_right]; exact nA
    · rw [unf_union_merge _ (uA m (by omega)) (uB m (by omega)) ta tb ea eb (el_ne_none g ha ta ea)
        (el_ne_none g hb tb eb) nA.static nB.static]
      exact mrun m

theorem el_diff {a b : Term} (ha : EL Nd L N a) (hb : EL Nd L N b) : ∃ c, EL Nd L N c ∧ ∀ m, K ≤ m →
    Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b = .ok c := by
  have hK := g.hK
  have hterm := e0_term g
  by_cases tb : b = .atom "term"
  · subst tb; exact ⟨_, el_none g, fun m _ => diff_term_right _ _⟩
  by_cases eb : b = .map []
  · subst eb; exact ⟨a, ha, fun m _ => diff_none_r _ _⟩
  obtain ⟨B, uB, nB, hB⟩ := unfEL g hb tb
  by_cases eB : B = []
  · subst eB
    by_cases ta : a = .atom "term"
    · subst ta; exact ⟨_, elT g, fun m hm => diff_term_empty _ (uB m (by omega)) tb eb⟩
    obtain ⟨A, uA, nA, hA⟩ := unfEL g ha ta
    exact ⟨_, el_map g nA hA, fun m hm => diff_empty_unf _ (uA m (by omega)) (uB m (by omega)) ta tb eb nA.static⟩
  have neB : b ≠ .map [] → B ≠ [] := fun _ => eB
  by_cases ta : a = .atom "term"
  · subst ta
    obtain ⟨T, term, -⟩ := unfolded_term_fields
    obtain ⟨C, run, nC, -⟩ := nest_diff_fold hterm (.atom "term") T B (Basic.nest hterm (term_basic term).1) nB
      (Or.inr ⟨rfl, neB eb, term⟩)
    have hC := retD_iff.mp (bare_maps_hashD g.hN g.leaf K (g.term T term) hB).2.2 _
      (by rw [← diff_term_dyn _ term (neB eb) nB.static]; exact run K (by omega))
    exact ⟨_, el_map g nC hC, fun m hm => by rw [unf_diff_term _ (uB m (by omega)) tb (neB eb)]; exact run m (by omega)⟩
  obtain ⟨A, uA, nA, hA⟩ := unfEL g ha ta
  obtain ⟨C, run, nC, -⟩ := nest_diff_fold hterm (.map A) A B nA nB (Or.inl rfl)
  have hC := retD_iff.mp (bare_diff_maps_hashD g.hN g.leaf K nA.static nB.static hA hB) _ (run K (by omega))
  exact ⟨_, el_map g nC hC, fun m hm => by rw [unf_diff _ (uA m (by have := g.hK; omega)) (uB m (by have := g.hK; omega)) ta tb eb (neB eb)]; exact run m (by omega)⟩

theorem elTail : TailOk (EL Nd L N) := by
  intro e he
  have hterm := e0_term g
  by_cases te : e = .atom "term"
  · subst te
    obtain ⟨T, run, bT⟩ := tail_term
    exact ⟨_, fun m _ => run _, el_map g (Basic.nest hterm bT) (g.tail T run)⟩
  obtain ⟨A, uA, nA, hA⟩ := unfEL g he te
  have hsub : HashD N (· ∈ L) (.map (noList A)) :=
    hashD_map.mpr ((hashD_map.mp hA).sub fun _ me => (List.mem_filter.mp me).1)
  refine ⟨_, fun m hm => ?_, el_map g nA.noList hsub⟩
  rcases uA m hm with ⟨rfl, -⟩ | rfl | ⟨⟨x, y, z, rfl⟩, r, ra, rr⟩
  · exact absurd rfl te
  · exact tail_map _ _
  · rw [Elixir.Module.Types.Descr.«list_tail_unfold/1».eq_def]
    rcases rr with ⟨rfl, ta⟩ | rfl <;>
      simp [*, unfold_map, unfold_term, Erlang.maps.«remove/2», noList]


theorem nestU_of {M : List (Term × Term)} (nM : NestFields (E0 Nd L N) M) (hM : HashD N (· ∈ L) (.map M)) :
    NestU (EL Nd L N) (univ Nd L N) (fun _ w => HashD N (· ∈ L) w) M := by
  refine ⟨nest_el g nM, fun name w h => ?_⟩
  have hw := hashD_mapLookup (hashD_map.mp hM) h
  exact ⟨fieldKeys_of (nest_el g nM |>.fields name w h) hw, hw⟩

/-- The element types of a group satisfy what the termination induction needs. -/
theorem group_totOk : TotOk (EL Nd L N) (univ Nd L N) (fun _ w => HashD N (· ∈ L) w) K := by
  have hK := g.hK
  have hterm := elT g
  refine ⟨hterm, el_none g, by omega, fun ha hb => el_inter g ha hb, ⟨fun ha hb => el_diff g ha hb⟩,
    fun ha hb => el_union g ha hb, fun {a} ha => ?_, elTail g, ?_, fun {a} ha => ?_, ?_, ?_, ?_⟩
  · rcases ha with ⟨-, rfl | mn | ⟨M, rfl, nM⟩⟩
    · exact Or.inl rfl
    · exact (g.nodes a mn).2.1
    · exact Or.inr (Or.inl ⟨M, rfl, nM.static⟩)
  · obtain ⟨T, term, -⟩ := unfolded_term_fields
    exact ⟨T, term, nestU_of g (Basic.nest (e0_term g) (term_basic term).1) (g.term T term)⟩
  · rcases ha with ⟨hd, rfl | mn | ⟨M, rfl, nM⟩⟩
    · exact Or.inl rfl
    · obtain ⟨tr, -, -, r, run, hr, rr⟩ := g.nodes a mn
      refine Or.inr (Or.inr ⟨tr, univ_node mn, r, ?_, ?_, fun m hm => run m (by omega)⟩)
      · rcases rr with rfl | ⟨R, rfl, nR⟩
        · exact hterm
        · exact el_map g nR hr
      · rcases rr with rfl | ⟨R, rfl, nR⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨R, rfl, nestU_of g nR hr⟩
    · exact Or.inr (Or.inl ⟨M, rfl, nestU_of g nM hd⟩)
  · rintro name x y ⟨nx, -, hx⟩ ⟨ny, -, hy⟩
    obtain ⟨r, run, k⟩ := nfield_diff hterm nx ny
    have hr := (kind3_hashD g.hN g.leaf 1).2.2 (.atom name) x y r (run 0) (.atom _) hx hy
    exact ⟨r, run, fun kk => ⟨k kk, fieldKeys_of (k kk) hr, hr⟩⟩
  · rintro name x y ⟨nx, -, hx⟩ ⟨ny, -, hy⟩
    obtain ⟨r, run, k⟩ := nfield_inter nx ny
    have hr := (kind3_hashD g.hN g.leaf 1).2.1 (.atom name) x y r (run 0) (.atom _) hx hy
    exact ⟨r, run, fun kk => ⟨k kk, fieldKeys_of (k kk) hr, hr⟩⟩
  · rintro name x y ⟨nx, -, hx⟩ ⟨ny, -, hy⟩ nm
    have nm' : name = "tuple" ∨ name = "map" ∨ name = "list" := by rcases nm with rfl | rfl | rfl <;> simp
    exact univ_disj nm (field_bdds nx nm' hx) (field_bdds ny nm' hy)

end


/-! Every finite set of terms keeps the deep invariant for some literals and bound. -/

theorem HashD.mono {N N' : Nat} {Lf Lf' : Term → Prop} (hL : ∀ x, Lf x → Lf' x) (hN : N ≤ N') {t : Term}
    (h : HashD N Lf t) : HashD N' Lf' t := by
  induction h with
  | integer i => exact .integer i
  | float f => exact .float f
  | atom s => exact .atom s
  | reference r => exact .reference r
  | function e m n a caps _ ih => exact .function e m n a caps ih
  | pid p => exact .pid p
  | tuple l _ h5 h3 ih => exact .tuple l ih (fun h a b c d e => by have := h5 h a b c d e; omega) (fun k x y e => hL _ (h3 k x y e))
  | map es _ _ hk ih₁ ih₂ => exact .map es ih₁ ih₂ (fun e me i ei => by have := hk e me i ei; omega)
  | nil => exact .nil
  | cons a b _ _ iha ihb => exact .cons a b iha ihb
  | bitstring bs lb v => exact .bitstring bs lb v

/-- Terms that keep the deep invariant for literals `L` that keep it too. -/
def Closed (L : List Term) (N : Nat) (t : Term) : Prop := HashD N (· ∈ L) t ∧ ∀ x ∈ L, HashD N (· ∈ L) x

theorem closed_mono {L L' : List Term} {N N' : Nat} (hL : ∀ x ∈ L, x ∈ L') (hN : N ≤ N') {t : Term}
    (h : HashD N (· ∈ L) t) : HashD N' (· ∈ L') t := HashD.mono (fun x m => hL x m) hN h

/-- Finitely many terms keeping the invariant for their own literals keep it for common ones. -/
theorem closed_list {α : Type} (f : α → Term) :
    ∀ l : List α, (∀ x ∈ l, ∃ L N, Closed L N (f x)) →
      ∃ (L : List Term) (N : Nat), (∀ x ∈ l, HashD N (· ∈ L) (f x)) ∧ ∀ y ∈ L, HashD N (· ∈ L) y
  | [], _ => ⟨[], 0, by simp, by simp⟩
  | x :: xs, h => by
    obtain ⟨L₁, N₁, hx, cl₁⟩ := h x List.mem_cons_self
    obtain ⟨L₂, N₂, hxs, cl₂⟩ := closed_list f xs fun y m => h y (List.mem_cons_of_mem _ m)
    have s₁ : ∀ y ∈ L₁, y ∈ L₁ ++ L₂ := fun y m => List.mem_append_left _ m
    have s₂ : ∀ y ∈ L₂, y ∈ L₁ ++ L₂ := fun y m => List.mem_append_right _ m
    refine ⟨L₁ ++ L₂, max N₁ N₂, fun y my => ?_, fun y my => ?_⟩
    · rcases List.mem_cons.mp my with rfl | my
      · exact closed_mono s₁ (Nat.le_max_left _ _) hx
      · exact closed_mono s₂ (Nat.le_max_right _ _) (hxs y my)
    · rcases List.mem_append.mp my with my | my
      · exact closed_mono s₁ (Nat.le_max_left _ _) (cl₁ y my)
      · exact closed_mono s₂ (Nat.le_max_right _ _) (cl₂ y my)

def head5 : List Term → Nat
  | [.integer h, _, _, _, _] => h.natAbs + 1
  | _ => 0

def keysBound : List (Term × Term) → Nat
  | [] => 0
  | e :: es => max (match e.1 with | .integer i => i.natAbs + 1 | _ => 0) (keysBound es)

theorem keysBound_lt : ∀ {es : List (Term × Term)} {e : Term × Term}, e ∈ es → ∀ i : Int, e.1 = .integer i →
    i.natAbs < keysBound es
  | x :: xs, e, me, i, ei => by
    rcases List.mem_cons.mp me with rfl | me
    · simp only [keysBound, ei]; omega
    · have := keysBound_lt me i ei; simp only [keysBound]; omega

theorem exists_closed (t : Term) : ∃ L N, Closed L N t := by
  induction t with
  | integer i => exact ⟨[], 0, .integer i, by simp⟩
  | float f => exact ⟨[], 0, .float f, by simp⟩
  | atom s => exact ⟨[], 0, .atom s, by simp⟩
  | reference r => exact ⟨[], 0, .reference r, by simp⟩
  | pid p => exact ⟨[], 0, .pid p, by simp⟩
  | nil => exact ⟨[], 0, .nil, by simp⟩
  | bitstring bs lb v => exact ⟨[], 0, .bitstring bs lb v, by simp⟩
  | cons a b iha ihb =>
    obtain ⟨L, N, h, cl⟩ := closed_list id [a, b] (by simp; exact ⟨iha, ihb⟩)
    exact ⟨L, N, .cons a b (h a (by simp)) (h b (by simp)), cl⟩
  | function e m n a caps ih =>
    obtain ⟨L, N, h, cl⟩ := closed_list id caps.toList (fun x mx => ih x (by simpa using mx))
    exact ⟨L, N, .function e m n a caps h, cl⟩
  | tuple xs ih =>
    obtain ⟨l⟩ := xs
    obtain ⟨L, N, h, cl⟩ := closed_list id l (fun x mx => ih x (by simpa using mx))
    have sub : ∀ y ∈ L, y ∈ L ++ [.tuple ⟨l⟩] := fun y m => List.mem_append_left _ m
    have self : HashD (max N (head5 l)) (· ∈ L ++ [.tuple ⟨l⟩]) (.tuple ⟨l⟩) := by
      refine hashD_tuple.mpr ⟨fun x mx => closed_mono sub (Nat.le_max_left _ _) (h x mx), fun hh a b c d e => ?_,
        fun k x y e => by simp⟩
      subst e; simp only [head5]; omega
    refine ⟨L ++ [.tuple ⟨l⟩], max N (head5 l), self, fun y my => ?_⟩
    rcases List.mem_append.mp my with my | my
    · exact closed_mono sub (Nat.le_max_left _ _) (cl y my)
    · simp at my; subst my; exact self
  | map es ih =>
    obtain ⟨L, N, h, cl⟩ := closed_list id (es.flatMap fun e => [e.1, e.2]) (fun x mx => by
      obtain ⟨e, me, mx⟩ := List.mem_flatMap.mp mx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at mx
      rcases mx with rfl | rfl
      · exact (ih e.1 e.2 me).1
      · exact (ih e.1 e.2 me).2)
    have le : N ≤ max N (keysBound es) := Nat.le_max_left _ _
    refine ⟨L, max N (keysBound es), .map es (fun e me => closed_mono (fun _ m => m) le (h e.1 ?_))
      (fun e me => closed_mono (fun _ m => m) le (h e.2 ?_))
      (fun e me i ei => by have := keysBound_lt me i ei; omega), fun y my => closed_mono (fun _ m => m) le (cl y my)⟩
    · exact List.mem_flatMap.mpr ⟨e, me, by simp⟩
    · exact List.mem_flatMap.mpr ⟨e, me, by simp⟩

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The nodes of a group are finitely many: equations hold finitely many constructor arguments (`EnvOk F S A`), and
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

theorem expOf_spec {k : Int} {S : List (Term × Term)} {A : List Term} {F : Prop} (env : EnvOk F S A) {n : Term} (hn : VarOf S n)
    {a : Term} (ma : a ∈ groupArgs A n) : ExpOf k S A a (expOf k S A a) := by
  have syn : Syn (VarOf S) A F Bool.true a := by
    rcases List.mem_cons.mp ma with rfl | ma
    · exact .var _ hn
    · exact env.2.1 a (List.mem_filter.mp ma).1
  have ex : ∃ r, ExpOf k S A a r := rexpand_node_run env syn
  simp only [expOf, ex, dif_pos]
  exact Classical.choose_spec ex

/-- Contractive equations give a group that terminates its checks. -/
theorem group_ok {k : Int} {S : List (Term × Term)} {A : List Term} {F : Prop} (env : EnvOk F S A) {n : Term} (hn : VarOf S n) :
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
    · refine Or.inr ⟨R, e, ?_⟩
      rw [e] at hr
      refine NestFields.mono (fun x ⟨hx, hd⟩ => ⟨hd, ?_⟩) (nest_hashD nR hr)
      rcases hx with hx | ⟨b, mb, -, nb, rfl⟩
      · exact Or.inl hx
      · exact Or.inr (List.mem_map.mpr ⟨b, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨mb, by simpa using nb⟩), rfl⟩)


theorem root_mem {k : Int} {S : List (Term × Term)} {A : List Term} {n : Term} :
    .tuple #[.integer k, .tuple #[.atom "var", n], .map S] ∈ groupNodes k S A n :=
  List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩

/-- Termination of the checks on recursive types: for contractive equations, the element types holding the root node
decide emptiness, subtyping, and disjointness at every seen set, with the same results at every call depth from some
`K`. -/
theorem group_terminates {k : Int} {S : List (Term × Term)} {A : List Term} {F : Prop} (env : EnvOk F S A) {n : Term}
    (hn : VarOf S n) :
    ∃ (E : Term → Prop) (K : Nat), E (.tuple #[.integer k, .tuple #[.atom "var", n], .map S]) ∧ ElemOk E K ∧
      ElemDisj E K := by
  obtain ⟨L, N, g⟩ := group_ok (k := k) env hn
  obtain ⟨ops, jops⟩ := totOk_elemOk (group_totOk g)
  exact ⟨_, _, ⟨(g.nodes _ root_mem).2.2.1, Or.inr (Or.inl root_mem)⟩, ops, jops⟩

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Checks on types nested over a group terminate: the types of depth `n + 1` hold the group's nodes and maps whose
literals hold types of depth `n`, and the group's own element types are depth 0. -/

/-! Public checks through unfoldings. -/

theorem sub2_eq (d : Dispatcher) (a b : Term) :
    Elixir.Module.Types.Descr.«subtype?/2» d a b = Elixir.Module.Types.Descr.«subtype?/3» d a b (.map []) := by
  rw [Elixir.Module.Types.Descr.«subtype?/2».eq_def]

theorem empty1_term (d : Dispatcher) : Elixir.Module.Types.Descr.«empty?/1» d (.atom "term") = .ok (.atom "false") := by
  rw [Elixir.Module.Types.Descr.«empty?/1».eq_def]; rfl

theorem empty1_map (d : Dispatcher) (X : List (Term × Term)) :
    Elixir.Module.Types.Descr.«empty?/1» d (.map X) = Elixir.Module.Types.Descr.«empty_seen?/2» d (.map X) (.map []) := by
  rw [Elixir.Module.Types.Descr.«empty?/1».eq_def]

theorem empty1_triple (d : Dispatcher) (x y z : Term) :
    Elixir.Module.Types.Descr.«empty?/1» d (.tuple #[x, y, z]) =
      Elixir.Module.Types.Descr.«empty_seen?/2» d (.tuple #[x, y, z]) (.map []) := by
  rw [Elixir.Module.Types.Descr.«empty?/1».eq_def]

theorem disj2_term_l (d : Dispatcher) (b : Term) :
    Elixir.Module.Types.Descr.«disjoint?/2» d (.atom "term") b = Elixir.Module.Types.Descr.«empty?/1» d b := by
  rw [Elixir.Module.Types.Descr.«disjoint?/2».eq_def]
  split <;> simp_all

theorem disj2_term_r (d : Dispatcher) (a : Term) :
    Elixir.Module.Types.Descr.«disjoint?/2» d a (.atom "term") = Elixir.Module.Types.Descr.«empty?/1» d a := by
  rw [Elixir.Module.Types.Descr.«disjoint?/2».eq_def]
  split <;> simp_all

theorem upper_static_map {d : Dispatcher} {X : List (Term × Term)} (h : mapLookup X (.atom "dynamic") = none) :
    Elixir.Module.Types.Descr.«upper_bound/1» d (.map X) = .ok (.map X) := by
  unfold Elixir.Module.Types.Descr.«upper_bound/1»
  simp [getMapKeys_single, h]

theorem upper_unf (d : Dispatcher) {a : Term} {A : List (Term × Term)} (ha : Unf d a A) (na : a ≠ .atom "term")
    (sa : ∀ X, a = .map X → mapLookup X (.atom "dynamic") = Option.none)
    (sA : mapLookup A (.atom "dynamic") = Option.none) :
    (Elixir.Module.Types.Descr.«upper_bound/1» d a).bind (Elixir.Module.Types.Descr.«unfold/1» d) = .ok (.map A) := by
  rcases ha with ⟨rfl, -⟩ | rfl | ⟨⟨x, y, z, rfl⟩, r, ra, ⟨rfl, ta⟩ | rfl⟩
  · exact absurd rfl na
  · rw [upper_static_map (sa A rfl)]; exact unfold_map d A
  · rw [Elixir.Module.Types.Descr.«upper_bound/1».eq_def]
    simp [ra, unfold_term, ta, getMapKeys_single, getMapKeys_tuple, sA]
    exact unfold_map d A
  · rw [Elixir.Module.Types.Descr.«upper_bound/1».eq_def]
    simp [ra, getMapKeys_tuple, unfold_map, getMapKeys_single, sA]
    exact unfold_map d A

theorem disj2_unf (d : Dispatcher) {a b : Term} {A B : List (Term × Term)} (ha : Unf d a A) (hb : Unf d b B)
    (na : a ≠ .atom "term") (nb : b ≠ .atom "term")
    (sa : ∀ X, a = .map X → mapLookup X (.atom "dynamic") = Option.none)
    (sb : ∀ X, b = .map X → mapLookup X (.atom "dynamic") = Option.none)
    (sA : mapLookup A (.atom "dynamic") = Option.none) (sB : mapLookup B (.atom "dynamic") = Option.none) :
    Elixir.Module.Types.Descr.«disjoint?/2» d a b = Elixir.Module.Types.Descr.«disjoint?/2» d (.map A) (.map B) := by
  obtain ⟨T, term, -⟩ := unfolded_term_fields
  rw [Elixir.Module.Types.Descr.«disjoint?/2».eq_def, Elixir.Module.Types.Descr.«disjoint?/2».eq_def]
  rcases ha with ⟨rfl, -⟩ | rfl | ⟨⟨x, y, z, rfl⟩, r, ra, ⟨rfl, ta⟩ | rfl⟩
  · exact absurd rfl na
  all_goals rcases hb with ⟨rfl, -⟩ | rfl | ⟨⟨x', y', z', rfl⟩, r', rb, ⟨rfl, tb⟩ | rfl⟩
  all_goals first | exact absurd rfl nb | skip
  all_goals try (rw [term] at ta; obtain rfl : T = A := by simpa using ta)
  all_goals try (rw [term] at tb; obtain rfl : T = B := by simpa using tb)
  all_goals simp [*, upper_static_map sA, upper_static_map sB, unfold_map, unfold_term, getMapKeys_single, getMapKeys_tuple]

theorem disj2_maps (d : Dispatcher) {A B : List (Term × Term)}
    (sA : mapLookup A (.atom "dynamic") = Option.none) (sB : mapLookup B (.atom "dynamic") = Option.none) :
    Elixir.Module.Types.Descr.«disjoint?/2» d (.map A) (.map B) =
      Elixir.Module.Types.Descr.«disjoint_seen?/3» d (.map A) (.map B) (.map []) := by
  rw [Elixir.Module.Types.Descr.«disjoint?/2».eq_def, Elixir.Module.Types.Descr.«disjoint_seen?/3».eq_def]
  simp [Elixir.Module.Types.Descr.«non_disjoint_intersection?/2», sA, sB, getMapKeys_single,
    static_map sA, static_map sB, Erlang.erlang.«is_map/1», Lynx.Except.andAlso, Erlang.erlang.«not/1»]

theorem edsub_triple_term (d : Dispatcher) (x y z Sm : Term) :
    Elixir.Module.Types.Descr.«empty_difference_subtype?/3» d (.tuple #[x, y, z]) (.atom "term") Sm = .ok (.atom "true") := by
  rw [Elixir.Module.Types.Descr.«empty_difference_subtype?/3».eq_def]
  simp [getMapKeys_tuple]

/-- Element types whose public checks follow from their checks under seen sets: plain inclusion is inclusion at the
empty seen set, and plain disjointness is emptiness or disjointness at the empty seen set of their unfoldings. -/
theorem elemFun_of {X : Term → Prop} {K : Nat} (static : ∀ {a}, X a → StaticG a)
    (union : ∀ {a b}, X a → X b → ∃ c, X c ∧ ∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_union/2» (D m) a b = .ok c)
    (ops : ElemOk X K) (jops : ElemDisj X K)
    (unf : ∀ {a}, X a → a ≠ .atom "term" → ∃ A, (∀ m, K ≤ m → Unf (D m) a A) ∧ X (.map A) ∧
      mapLookup A (.atom "dynamic") = Option.none) :
    ElemFun X (K + 3) := by
  have emptyAt : ∀ {b}, X b → BoolAt (K + 3) (fun m => Elixir.Module.Types.Descr.«empty?/1» (D m) b) := by
    intro b hb
    rcases static hb with rfl | ⟨Y, rfl, -⟩ | ⟨k, x, S, rfl⟩
    · exact ⟨Bool.false, fun m _ => by dsimp only; rw [empty1_term]; rfl⟩
    · obtain ⟨e, he⟩ := ops.empty hb []
      exact ⟨e, fun m hm => by dsimp only; rw [empty1_map]; exact he m (by omega)⟩
    · obtain ⟨e, he⟩ := ops.empty hb []
      exact ⟨e, fun m hm => by dsimp only; rw [empty1_triple]; exact he m (by omega)⟩
  refine ⟨static, fun ha hb => let ⟨c, hc, run⟩ := union ha hb; ⟨c, hc, fun m hm => run m (by omega)⟩,
    fun {a b} ha hb _ => ?_, fun {a b} ha hb _ => ?_⟩
  · obtain ⟨s, hs⟩ := ops.gsub ha hb []
    exact ⟨s, fun m hm => by dsimp only; rw [sub2_eq]; exact hs m (by omega)⟩
  · by_cases ta : a = .atom "term"
    · subst ta
      obtain ⟨e, he⟩ := emptyAt hb
      exact ⟨e, fun m hm => by dsimp only; rw [disj2_term_l]; exact he m hm⟩
    by_cases tb : b = .atom "term"
    · subst tb
      obtain ⟨e, he⟩ := emptyAt ha
      exact ⟨e, fun m hm => by dsimp only; rw [disj2_term_r]; exact he m hm⟩
    obtain ⟨A, uA, xA, sA⟩ := unf ha ta
    obtain ⟨B, uB, xB, sB⟩ := unf hb tb
    have stat : ∀ {c}, X c → ∀ Y, c = .map Y → mapLookup Y (.atom "dynamic") = Option.none := by
      intro c hc Y e
      rcases static hc with rfl | ⟨Z, rfl, sZ⟩ | ⟨k, x, S, rfl⟩
      · cases e
      · cases e; exact sZ
      · cases e
    obtain ⟨s, hs⟩ := jops.disj xA xB []
    exact ⟨s, fun m hm => by
      dsimp only
      rw [disj2_unf _ (uA m (by omega)) (uB m (by omega)) ta tb (stat ha) (stat hb) sA sB, disj2_maps _ sA sB]
      exact hs m hm⟩


/-! Types over a group whose literals hold the element types `E`. -/

/-- The top type, the group's nodes, and maps nested over `E`. -/
def GT (Nd : List Term) (E : Term → Prop) (x : Term) : Prop :=
  x = .atom "term" ∨ x ∈ Nd ∨ ∃ M, x = .map M ∧ NestFields E M

/-- Nodes that expand from call depth 3 to the top type or to maps nested over `E`. -/
def NodesRun (Nd : List Term) (E : Term → Prop) : Prop :=
  ∀ n ∈ Nd, IsNode n ∧ ∃ r, (∀ m, 3 ≤ m → Elixir.Module.Types.Descr.«expand_node/1» (D m) n = .ok r) ∧
    (r = .atom "term" ∨ ∃ R, r = .map R ∧ NestFields E R)

section
variable {Nd : List Term} {E E' : Term → Prop}

theorem NodesRun.mono (h : ∀ e, E e → E' e) (nr : NodesRun Nd E) : NodesRun Nd E' :=
  fun n mn => let ⟨s, r, run, hr⟩ := nr n mn; ⟨s, r, run, hr.imp id fun ⟨R, e, nR⟩ => ⟨R, e, NestFields.mono h nR⟩⟩

theorem GT.mono (h : ∀ e, E e → E' e) {a : Term} (ha : GT Nd E a) : GT Nd E' a :=
  ha.imp id (Or.imp id fun ⟨M, e, nM⟩ => ⟨M, e, NestFields.mono h nM⟩)

theorem gt_nest {a : Term} (ha : NestC E a) : GT Nd E a := by
  rcases ha with rfl | ⟨M, rfl, nM⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨M, rfl, nM⟩)

end

section
variable {Nd : List Term} {E : Term → Prop} (hterm : E (.atom "term")) (nr : NodesRun Nd E)
include hterm nr

omit hterm in
theorem gt_static {a : Term} (ha : GT Nd E a) : StaticG a := by
  rcases ha with rfl | mn | ⟨M, rfl, nM⟩
  · exact Or.inl rfl
  · obtain ⟨⟨k, x, S, rfl⟩, -⟩ := nr a mn; exact Or.inr (Or.inr ⟨k, x, S, rfl⟩)
  · exact Or.inr (Or.inl ⟨M, rfl, nM.static⟩)

/-- Unfoldings of types over a group: maps nested over `E`. -/
theorem unfGT {a : Term} (ha : GT Nd E a) :
    ∃ A, (∀ m, 3 ≤ m → Unf (D m) a A) ∧ NestFields E A := by
  obtain ⟨T, term, -⟩ := unfolded_term_fields
  have nT : NestFields E T := Basic.nest hterm (term_basic term).1
  rcases ha with rfl | mn | ⟨M, rfl, nM⟩
  · exact ⟨T, fun m _ => Or.inl ⟨rfl, term⟩, nT⟩
  · obtain ⟨⟨k, x, S, rfl⟩, r, run, rr⟩ := nr a mn
    rcases rr with rfl | ⟨R, rfl, nR⟩
    · exact ⟨T, fun m hm => Or.inr (Or.inr ⟨⟨_, _, _, rfl⟩, _, run m hm, Or.inl ⟨rfl, term⟩⟩), nT⟩
    · exact ⟨R, fun m hm => Or.inr (Or.inr ⟨⟨_, _, _, rfl⟩, _, run m hm, Or.inr rfl⟩), nR⟩
  · exact ⟨M, fun m _ => Or.inr (Or.inl rfl), nM⟩

omit hterm in
theorem gt_ne_none {a : Term} (ha : GT Nd E a) (nt : a ≠ .atom "term") (ne : a ≠ .map []) :
    Term.compare (Term.fuel a (.map [])) a (.map []) ≠ .eq := by
  rcases ha with rfl | mn | ⟨M, rfl, -⟩
  · exact absurd rfl nt
  · obtain ⟨⟨k, x, S, rfl⟩, -⟩ := nr a mn; exact triple_ne_none
  · exact map_ne_none fun e => ne (by rw [e])

theorem gt_inter {a b : Term} (ha : GT Nd E a) (hb : GT Nd E b) : ∃ c, GT Nd E c ∧ ∀ m, 3 ≤ m →
    Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c := by
  by_cases ta : a = .atom "term"
  · subst ta
    exact ⟨b, hb, fun m _ => by unfold Elixir.Module.Types.Descr.«bare_intersection/2»; rfl⟩
  by_cases tb : b = .atom "term"
  · subst tb
    exact ⟨a, ha, fun m _ => inter_term_right _ _⟩
  obtain ⟨A, uA, nA⟩ := unfGT hterm nr ha
  obtain ⟨B, uB, nB⟩ := unfGT hterm nr hb
  obtain ⟨C, run, nC, -⟩ := nest_inter A B nA nB
  exact ⟨_, Or.inr (Or.inr ⟨C, rfl, nC⟩), fun m hm => by
    rw [unf_inter _ (uA m hm) (uB m hm) ta tb]; exact run m (by omega)⟩

theorem gt_union {a b : Term} (ha : GT Nd E a) (hb : GT Nd E b) : ∃ c, GT Nd E c ∧ ∀ m, 3 ≤ m →
    Elixir.Module.Types.Descr.«bare_union/2» (D m) a b = .ok c := by
  by_cases ta : a = .atom "term"
  · subst ta; exact ⟨_, Or.inl rfl, fun m _ => union_term_l _ _⟩
  by_cases tb : b = .atom "term"
  · subst tb; exact ⟨_, Or.inl rfl, fun m _ => union_any_term _ _⟩
  by_cases ea : a = .map []
  · subst ea; exact ⟨b, hb, fun m _ => union_none_l _ tb⟩
  by_cases eb : b = .map []
  · subst eb; exact ⟨a, ha, fun m _ => union_none_r _ ta (gt_ne_none nr ha ta ea)⟩
  obtain ⟨A, uA, nA⟩ := unfGT hterm nr ha
  obtain ⟨B, uB, nB⟩ := unfGT hterm nr hb
  by_cases ne : A ≠ [] ∧ B ≠ []
  · obtain ⟨C, run, nC, -⟩ := nest_union A B nA nB
    exact ⟨_, Or.inr (Or.inr ⟨C, rfl, nC⟩), fun m hm => by
      rw [unf_union _ (uA m hm) (uB m hm) ta tb ea eb ne.1 ne.2]; exact run m (by omega)⟩
  · have eAB : A = [] ∨ B = [] := by
      by_cases hA0 : A = []
      · exact Or.inl hA0
      · exact Or.inr (Classical.byContradiction fun hB0 => ne ⟨hA0, hB0⟩)
    have mrun : ∀ m, (Erlang.maps.«merge_with/3» (D m) (.function false "Elixir.Module.Types.Descr" "bare_union" 3 #[])
        (.map A) (.map B) : Except Exception Term) = .ok (.map (mergeList (fun _ _ _ => .nil) A B)) := fun m =>
      merge_with_eq _ _ _ _ A B _ (fun e me v hv => by
        rcases eAB with h | h
        · subst h; simp [mapLookup] at hv
        · subst h; simp at me)
    refine ⟨.map (mergeList (fun _ _ _ => .nil) A B), Or.inr (Or.inr ⟨_, rfl, ?_⟩), fun m hm => ?_⟩
    · rcases eAB with h | h
      · subst h
        exact NestFields.congr nB (mergeList_nil_lookup _ B)
      · subst h
        rw [mergeList_nil_right]; exact nA
    · rw [unf_union_merge _ (uA m hm) (uB m hm) ta tb ea eb (gt_ne_none nr ha ta ea)
        (gt_ne_none nr hb tb eb) nA.static nB.static]
      exact mrun m

theorem gt_diff {a b : Term} (ha : GT Nd E a) (hb : GT Nd E b) : ∃ c, GT Nd E c ∧ ∀ m, 3 ≤ m →
    Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b = .ok c := by
  have none : GT Nd E (.map []) :=
    Or.inr (Or.inr ⟨[], rfl, ⟨fun q h => by simp [mapLookup] at h, fun name w h => by simp [mapLookup] at h⟩⟩)
  by_cases tb : b = .atom "term"
  · subst tb; exact ⟨_, none, fun m _ => diff_term_right _ _⟩
  by_cases eb : b = .map []
  · subst eb; exact ⟨a, ha, fun m _ => diff_none_r _ _⟩
  obtain ⟨B, uB, nB⟩ := unfGT hterm nr hb
  by_cases eB : B = []
  · subst eB
    by_cases ta : a = .atom "term"
    · subst ta; exact ⟨_, Or.inl rfl, fun m hm => diff_term_empty _ (uB m hm) tb eb⟩
    obtain ⟨A, uA, nA⟩ := unfGT hterm nr ha
    exact ⟨_, Or.inr (Or.inr ⟨A, rfl, nA⟩), fun m hm => diff_empty_unf _ (uA m hm) (uB m hm) ta tb eb nA.static⟩
  by_cases ta : a = .atom "term"
  · subst ta
    obtain ⟨T, term, -⟩ := unfolded_term_fields
    obtain ⟨C, run, nC, -⟩ := nest_diff_fold hterm (.atom "term") T B (Basic.nest hterm (term_basic term).1) nB
      (Or.inr ⟨rfl, eB, term⟩)
    exact ⟨_, Or.inr (Or.inr ⟨C, rfl, nC⟩), fun m hm => by rw [unf_diff_term _ (uB m hm) tb eB]; exact run m hm⟩
  obtain ⟨A, uA, nA⟩ := unfGT hterm nr ha
  obtain ⟨C, run, nC, -⟩ := nest_diff_fold hterm (.map A) A B nA nB (Or.inl rfl)
  exact ⟨_, Or.inr (Or.inr ⟨C, rfl, nC⟩), fun m hm => by rw [unf_diff _ (uA m hm) (uB m hm) ta tb eb eB]; exact run m hm⟩

theorem gt_tail : TailOk (GT Nd E) := by
  intro e he
  by_cases te : e = .atom "term"
  · subst te
    obtain ⟨T, run, bT⟩ := tail_term
    exact ⟨_, fun m _ => run _, Or.inr (Or.inr ⟨T, rfl, Basic.nest hterm bT⟩)⟩
  obtain ⟨A, uA, nA⟩ := unfGT hterm nr he
  refine ⟨_, fun m hm => ?_, Or.inr (Or.inr ⟨_, rfl, nA.noList⟩)⟩
  rcases uA m hm with ⟨rfl, -⟩ | rfl | ⟨⟨x, y, z, rfl⟩, r, ra, rr⟩
  · exact absurd rfl te
  · exact tail_map _ _
  · rw [Elixir.Module.Types.Descr.«list_tail_unfold/1».eq_def]
    rcases rr with ⟨rfl, ta⟩ | rfl <;>
      simp [*, unfold_map, unfold_term, Erlang.maps.«remove/2», noList]

/-- Checks on types over a group run when they run on the nested types. -/
theorem gtOk {K : Nat} (ops : ElemOk (NestC E) K) : ElemOk (GT Nd E) (K + 3) := by
  refine ⟨Or.inl rfl, fun ha hb => let ⟨c, hc, run⟩ := gt_inter hterm nr ha hb; ⟨c, hc, fun m hm => run m (by omega)⟩,
    fun {a} ha S _ => ?_,
    Or.inr (Or.inr ⟨[], rfl, ⟨fun q h => by simp [mapLookup] at h, fun name w h => by simp [mapLookup] at h⟩⟩),
    by omega, fun {a b} ha hb S _ => ?_, fun {a b} ha hb S _ => ?_⟩
  · rcases ha with rfl | mn | ⟨M, rfl, nM⟩
    · obtain ⟨e, he⟩ := ops.empty (Or.inl rfl) S
      exact ⟨e, fun m hm => he m (by omega)⟩
    · obtain ⟨⟨k, x, Sx, rfl⟩, r, run, rr⟩ := nr _ mn
      have tr : IsTriple (.tuple #[.integer k, x, .map Sx]) := ⟨_, _, _, rfl⟩
      cases seen : seenK S (.tuple #[.integer k, x, .map Sx])
      · obtain ⟨S', put⟩ : ∃ S', Erlang.maps.«put/3» (.tuple #[.integer k, x, .map Sx]) (.atom "true") (.map S) =
            .ok (.map S') := by simp [Erlang.maps.«put/3»]
        have hr : NestC E r := by
          rcases rr with rfl | ⟨R, rfl, nR⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨R, rfl, nR⟩
        obtain ⟨e, he⟩ := ops.empty hr S'
        exact ⟨e, fun m hm => by rw [empty_node_fresh _ tr seen put (run m (by omega))]; exact he m (by omega)⟩
      · exact ⟨Bool.true, fun m _ => by rw [empty_node_seen _ tr seen]; rfl⟩
    · obtain ⟨e, he⟩ := ops.empty (Or.inr ⟨M, rfl, nM⟩) S
      exact ⟨e, fun m hm => he m (by omega)⟩
  · by_cases tb : b = .atom "term"
    · subst tb
      refine ⟨Bool.true, fun m _ => ?_⟩
      rcases gt_static nr ha with rfl | ⟨Y, rfl, sY⟩ | ⟨k, x, Sx, rfl⟩
      · exact edsub_term_right _ _ (Or.inl rfl)
      · exact edsub_term_right _ _ (Or.inr ⟨Y, rfl, sY⟩)
      · exact edsub_triple_term _ _ _ _ _
    obtain ⟨A, uA, nA⟩ := unfGT hterm nr ha
    obtain ⟨B, uB, nB⟩ := unfGT hterm nr hb
    obtain ⟨s, hs⟩ := ops.sub (Or.inr ⟨A, rfl, nA⟩) (Or.inr ⟨B, rfl, nB⟩) S
    exact ⟨s, fun m hm => by
      rw [unf_edsub _ (uA m (by omega)) (uB m (by omega)) tb nA.static nB.static]; exact hs m (by omega)⟩
  · obtain ⟨A, uA, nA⟩ := unfGT hterm nr ha
    obtain ⟨B, uB, nB⟩ := unfGT hterm nr hb
    obtain ⟨s, hs⟩ := ops.gsub (Or.inr ⟨A, rfl, nA⟩) (Or.inr ⟨B, rfl, nB⟩) S
    exact ⟨s, fun m hm => by
      rw [unf_sub3 _ (uA m (by omega)) (uB m (by omega)) nA.static nB.static,
        ← unf_sub3 _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) nA.static nB.static]
      exact hs m (by omega)⟩

theorem gtDiff : ElemDiff (GT Nd E) 3 := ⟨fun ha hb => gt_diff hterm nr ha hb⟩

theorem gtDisj {K : Nat} (ops : ElemOk (NestC E) K) (jops : ElemDisj (NestC E) K) : ElemDisj (GT Nd E) (K + 3) := by
  have gops := gtOk hterm nr ops
  have viaInter : ∀ {a b}, GT Nd E a → GT Nd E b → ∀ S : List (Term × Term), (∀ d,
      Elixir.Module.Types.Descr.«disjoint_seen?/3» d a b (.map S) =
        (Elixir.Module.Types.Descr.«bare_intersection/2» d a b).bind
          fun c => Elixir.Module.Types.Descr.«empty_seen?/2» d c (.map S)) →
      BoolAt (K + 3 + 3) (fun m => Elixir.Module.Types.Descr.«disjoint_seen?/3» (D m) a b (.map S)) := by
    intro a b ha hb S eq
    obtain ⟨c, hc, rc⟩ := gops.inter ha hb
    obtain ⟨e, he⟩ := gops.empty hc S
    exact ⟨e, fun m hm => by dsimp only; rw [eq, rc m (by omega)]; exact he m (by omega)⟩
  have nonmap : ∀ {a}, a ∈ Nd → ∀ X, a ≠ .map X := fun mn X e => by
    obtain ⟨⟨k, x, S, rfl⟩, -⟩ := nr _ mn; cases e
  refine ⟨fun {a b} ha hb S _ => ?_⟩
  rcases ha with rfl | mn | ⟨M, rfl, nM⟩
  · rcases hb with rfl | mn' | ⟨M', rfl, nM'⟩
    · exact (jops.disj (Or.inl rfl) (Or.inl rfl) S).mono (by omega)
    · exact viaInter (Or.inl rfl) (Or.inr (Or.inl mn')) S fun d => disj_seen_nonmap_r d _ _ (nonmap mn')
    · exact (jops.disj (Or.inl rfl) (Or.inr ⟨M', rfl, nM'⟩) S).mono (by omega)
  · exact viaInter (Or.inr (Or.inl mn)) hb S fun d => disj_seen_nonmap_l d _ _ (nonmap mn)
  · rcases hb with rfl | mn' | ⟨M', rfl, nM'⟩
    · exact (jops.disj (Or.inr ⟨M, rfl, nM⟩) (Or.inl rfl) S).mono (by omega)
    · exact viaInter (Or.inr (Or.inr ⟨M, rfl, nM⟩)) (Or.inr (Or.inl mn')) S
        fun d => disj_seen_nonmap_r d _ _ (nonmap mn')
    · exact (jops.disj (Or.inr ⟨M, rfl, nM⟩) (Or.inr ⟨M', rfl, nM'⟩) S).mono (by omega)

theorem gtFun {K : Nat} (hK : 3 ≤ K) (ops : ElemOk (GT Nd E) K) (jops : ElemDisj (GT Nd E) K) :
    ElemFun (GT Nd E) (K + 3) :=
  elemFun_of (gt_static nr)
    (fun ha hb => let ⟨c, hc, run⟩ := gt_union hterm nr ha hb; ⟨c, hc, fun m hm => run m (by omega)⟩) ops jops
    (fun {a} ha _ => let ⟨A, uA, nA⟩ := unfGT hterm nr ha;
      ⟨A, fun m hm => uA m (by omega), Or.inr (Or.inr ⟨A, rfl, nA⟩), nA.static⟩)

end


/-- What termination of checks needs of a class of element types, at every call depth from `K`. -/
structure ClassOk (X : Term → Prop) (K : Nat) : Prop where
  ops : ElemOk X K
  dops : ElemDiff X K
  jops : ElemDisj X K
  fops : ElemFun X K
  none : X (.map [])
  tail : TailOk X

theorem ClassOk.mono {X : Term → Prop} {K K' : Nat} (c : ClassOk X K) (le : K ≤ K') : ClassOk X K' :=
  ⟨c.ops.mono le, c.dops.mono le, c.jops.mono le, c.fops.mono le, c.none, c.tail⟩

/-- Types over a group whose literals hold a class of element types make a class of element types. -/
theorem gt_classOk {Nd : List Term} {E : Term → Prop} {K : Nat} (nr : NodesRun Nd E) (c : ClassOk E K) :
    ClassOk (GT Nd E) (K + 17) := by
  have hterm := c.ops.term
  have nops := nestOk c.ops c.dops c.jops c.fops c.none c.tail
  have njops := nestDisj c.ops c.dops c.jops c.fops c.none c.tail
  have gops := gtOk hterm nr (nops.mono (Nat.le_add_right (K + 8) 3))
  have gjops := gtDisj hterm nr (nops.mono (Nat.le_add_right (K + 8) 3)) njops
  have gfops := gtFun hterm nr (by omega) gops gjops
  exact ⟨gops.mono (by omega), (gtDiff hterm nr).mono (by omega), gjops.mono (by omega), gfops,
    Or.inr (Or.inr ⟨[], rfl, ⟨fun q h => by simp [mapLookup] at h, fun name w h => by simp [mapLookup] at h⟩⟩),
    gt_tail hterm nr⟩


/-! The types of a group by nesting depth: depth 0 is the group's own element types, depth `n + 1` the types whose
literals hold types of depth `n`. -/

def CN (Nd L : List Term) (N : Nat) : Nat → Term → Prop
  | 0 => EL Nd L N
  | n + 1 => GT Nd (CN Nd L N n)

section
variable {Nd L : List Term} {N K : Nat} (g : GroupOk Nd L N K)
include g

theorem cn_succ : ∀ {n : Nat} {a : Term}, CN Nd L N n a → CN Nd L N (n + 1) a
  | 0, a, h => by
    rcases h with ⟨-, rfl | mn | ⟨M, rfl, nM⟩⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl mn)
    · exact Or.inr (Or.inr ⟨M, rfl, nest_el g nM⟩)
  | n + 1, a, h => GT.mono (fun _ he => cn_succ he) h

theorem cn_le {n n' : Nat} (le : n ≤ n') {a : Term} (h : CN Nd L N n a) : CN Nd L N n' a := by
  induction le with
  | refl => exact h
  | step _ ih => exact cn_succ g ih

theorem e0_cn (n : Nat) {e : Term} (h : E0 Nd L N e) : CN Nd L N n e :=
  cn_le g (Nat.zero_le n) (e0_el g h)

theorem cn_nodesRun (n : Nat) : NodesRun Nd (CN Nd L N n) := by
  intro nd mnd
  obtain ⟨⟨x, y, z, e⟩, st, -, r, run, -, rr⟩ := g.nodes nd mnd
  refine ⟨?_, r, fun m hm => run m (by have := g.hK; omega), ?_⟩
  · rcases st with h | ⟨X, h, -⟩ | ⟨k, a, S, h⟩
    · rw [e] at h; cases h
    · rw [e] at h; cases h
    · exact ⟨k, a, S, h⟩
  · rcases rr with h | ⟨R, h, nR⟩
    · exact Or.inl h
    · exact Or.inr ⟨R, h, NestFields.mono (fun _ he => e0_cn g n he) nR⟩

/-- The group's own element types make a class of element types. -/
theorem el_classOk : ∃ K', ClassOk (EL Nd L N) K' := by
  obtain ⟨ops, jops⟩ := totOk_elemOk (group_totOk g)
  have T := group_totOk g
  generalize K + 14 * ((univ Nd L N).length + 1) = K₁ at ops jops
  have hK := g.hK
  have fops := elemFun_of (K := K₁ + K) T.static
    (fun ha hb => let ⟨c, hc, run⟩ := T.union ha hb; ⟨c, hc, fun m hm => run m (by omega)⟩)
    (ops.mono (by omega)) (jops.mono (by omega))
    (fun {a} ha nt => let ⟨A, uA, nA, hA⟩ := unfEL g ha nt;
      ⟨A, fun m hm => uA m (by omega), el_map g nA hA, nA.static⟩)
  exact ⟨K₁ + K + 3, ⟨ops.mono (by omega), T.dops.mono (by omega), jops.mono (by omega), fops, el_none g, T.tail⟩⟩

/-- Checks terminate on the types nested over a group, at every depth. -/
theorem cn_classOk : ∀ n, ∃ K', ClassOk (CN Nd L N n) K'
  | 0 => el_classOk g
  | n + 1 => let ⟨K', c⟩ := cn_classOk n; ⟨K' + 17, gt_classOk (cn_nodesRun g n) c⟩

end

end Elixir.STTDescrProofsTest.Nest
