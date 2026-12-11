module

public import Erlang.program
public import RecArrowStep
public import RecSpec
public import Levels

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The laws whose statements only check their inputs hold for every recursive node: the inputs the laws accept with
a node of `recursive_node?/1` are types with arrows of the node's group, under a deep invariant covering them, where
the public checks are exact. -/

/-- The nodes `recursive_node?/1` accepts belong to a group whose types with arrows of every depth, under a deep
invariant covering the terms `extra`, run and have exact emptiness, inclusion, and disjointness checks with no seen
set. -/
theorem recursive_group_exact {e : Term} (ce : Canonical e) (h : «recursive_node?/1» e = .ok Term.true)
    (extra : List Term) :
    ∃ (Nd L : List Term) (N : Nat), e ∈ Nd ∧ (∀ t ∈ extra, HashD N (· ∈ L) t) ∧ ∀ d, ∃ K,
      GClass (FunA (TDA Nd L N d)) Nd (TDA Nd L N d) nodeExp K ∧ ExactA Nd L N d nodeExp d K [] := by
  obtain ⟨k, n, S, A, rfl, env, hn, dis⟩ := recursive_node_spec ce h
  obtain ⟨L₀, N, g₀, hx⟩ := group_ok_ext (k := k) env hn extra
  obtain ⟨g, dc⟩ := group_dom g₀
  have no := nodesOk_of env hn dis g
  refine ⟨groupNodes k S A n, L₀ ++ domLits L₀, N, root_mem,
    fun t mt => closed_mono (fun x m => List.mem_append_left _ m) (Nat.le_refl _) (hx t mt), fun d => ?_⟩
  obtain ⟨K, ex⟩ := claim_all g no dc d (Nat.le_refl d)
  obtain ⟨K', gcs⟩ := gclassA_uniform g no d
  exact ⟨K + K', (gcs d (Nat.le_refl _)).monoK (by omega), (ex [] (invA_nil d)).mono (by omega)⟩

/-! Literals of hashed BDDs are hashed. -/

section
variable {N : Nat} {Lf : Term → Prop}

theorem hashD_allLits (w : Term) (hw : HashD N Lf w) : AllLits (HashD N Lf) w := by
  unfold AllLits
  split
  · rename_i x lit c u d
    have m : ∀ y ∈ [x, lit, c, u, d], HashD N Lf y := (hashD_tuple.mp hw).1
    exact ⟨m lit (by simp), hashD_allLits c (m c (by simp)), hashD_allLits u (m u (by simp)),
      hashD_allLits d (m d (by simp))⟩
  · exact hw
  · trivial
termination_by sizeOf w
decreasing_by
  all_goals simp_wf
  all_goals
    rename_i h
    subst h
    simp [Array.mk.sizeOf_spec]
    omega

theorem allLits_and2 {Q R S : Term → Prop} (h : ∀ x, Q x → R x → S x) (w : Term) (hq : AllLits Q w)
    (hr : AllLits R w) : AllLits S w := by
  unfold AllLits at hq hr ⊢
  split
  · rename_i x lit c u d
    simp only at hq hr
    exact ⟨h _ hq.1 hr.1, allLits_and2 h c hq.2.1 hr.2.1, allLits_and2 h u hq.2.2.1 hr.2.2.1,
      allLits_and2 h d hq.2.2.2 hr.2.2.2⟩
  · rename_i k x y _
    simp only at hq hr
    exact h _ hq hr
  · trivial
termination_by sizeOf w
decreasing_by
  all_goals simp_wf
  all_goals
    rename_i h
    subst h
    simp [Array.mk.sizeOf_spec]
    omega

theorem hashD_of_lookup {X : List (Term × Term)} (h : HashD N Lf (.map X)) {q w : Term}
    (hl : mapLookup X q = some w) : HashD N Lf w := by
  obtain ⟨p, mp, -, rfl⟩ := lookup_found _ q w hl
  cases h with
  | map _ _ h₂ _ => exact h₂ p mp

theorem hashD_tq {P : Term → Prop} (t : Term) (ht : TQ P t) (hh : HashD N Lf t) :
    TQ (fun e => P e ∧ HashD N Lf e) t := by
  refine ⟨ht.1, fun k tag l e x mx => ⟨ht.2 k tag l e x mx, ?_⟩⟩
  subst e
  exact hashD_list_mem ((hashD_tuple3.mp hh).2.2.1) x mx

theorem hashD_lq {P : Term → Prop} (t : Term) (ht : LQ P t) (hh : HashD N Lf t) :
    LQ (fun e => P e ∧ HashD N Lf e) t := by
  intro k a b e
  subst e
  have hx := hashD_tuple3.mp hh
  exact ⟨⟨(ht k a b rfl).1, hx.2.1⟩, ⟨(ht k a b rfl).2, hx.2.2.1⟩⟩

theorem hashD_fields {l : List (Term × Term)} (h : HashD N Lf (fieldsTerm l)) :
    ∀ e ∈ l, HashD N Lf e.1 ∧ HashD N Lf e.2 := by
  intro e me
  have := hashD_list_mem h (.tuple #[e.1, e.2]) (List.mem_map.mpr ⟨e, me, rfl⟩)
  have := (hashD_tuple.mp this).1
  exact ⟨this _ (by simp), this _ (by simp)⟩

theorem hashD_mq {P : Term → Prop} (t : Term) (ht : MQ P t) (hh : HashD N Lf t) :
    MQ (fun e => P e ∧ HashD N Lf e) t := by
  refine ⟨ht.1, fun k tag l e => ?_⟩
  obtain ⟨sorted, each, doms⟩ := ht.2 k tag l e
  subst e
  have hx := hashD_tuple3.mp hh
  have hl := hashD_fields hx.2.2.1
  refine ⟨sorted, fun x mx => ⟨(each x mx).1, fun u o eu => ⟨(each x mx).2 u o eu, ?_⟩⟩, fun dl edl => ?_⟩
  · have := (hl x mx).2
    rw [eu] at this
    exact (hashD_tuple.mp this).1 u (by simp)
  · obtain ⟨dk, dp⟩ := doms dl edl
    subst edl
    have hd := hashD_fields hx.2.1
    exact ⟨fun x mx => ⟨(dk x mx).1, (dk x mx).2, (hd x mx).2⟩, dp⟩

theorem hashD_funK {P : Term → Prop} {w : Term} (hw : FunK P w) (hh : HashD N Lf w) :
    FunK (fun e => P e ∧ HashD N Lf e) w := by
  obtain ⟨tag, R, rfl, ne, nk, lits⟩ := hw
  have hR : HashD N Lf (.map R) := (hashD_tuple.mp hh).1 _ (by simp)
  refine ⟨tag, R, rfl, ne, nk, fun q v hv => ?_⟩
  refine allLits_and2 (fun t ft ht => ?_) v (lits q v hv) (hashD_allLits v (hashD_of_lookup hR hv))
  intro k args ret e
  subst e
  have hx := hashD_tuple3.mp ht
  obtain ⟨pa, pr⟩ := ft k args ret rfl
  exact ⟨fun a ma => ⟨pa a ma, hashD_list_mem hx.2.1 a ma⟩, ⟨pr, hx.2.2.1⟩⟩

end

/-! The nested types of a recursive node, keyed and hashed, are types with arrows of the node's group. -/

section
variable {Nd L : List Term} {N : Nat}

theorem tda_zero {x : Term} (h : ELd FunTop Nd L N x) : TDA Nd L N 0 x := by
  show TDH Nd L N 0 x
  exact ⟨h, h.1⟩

theorem tda_term (d : Nat) : TDA Nd L N d (.atom "term") :=
  tda_mono (Nat.zero_le d) (tda_zero ⟨hashD_atom, Or.inl rfl⟩)

theorem tda_map {d : Nat} {X : List (Term × Term)}
    (sX : DescrC (FunA (TDA Nd L N d)) (TField (TDA Nd L N d)) (LF (TDA Nd L N d)) (MField (TDA Nd L N d)) X)
    (hX : HashD N (· ∈ L) (.map X)) : TDA Nd L N (d + 1) (.map X) := by
  show TDA Nd L N d (.map X) ∨ (MapC (FunA (TDA Nd L N d)) (TDA Nd L N d) (.map X) ∧ HashD N (· ∈ L) (.map X))
  exact Or.inr ⟨⟨X, rfl, sX⟩, hX⟩

/-- Maps whose fields `nested?/2` and `keyed_fields?/3` accept, with function fields of arrows, over element types
that are types with arrows of depth `d` when keyed and hashed. -/
theorem descrC_tda {d : Nat} {E : Term → Prop}
    (conv : ∀ e, E e → Keyed d e ∧ HashD N (· ∈ L) e → TDA Nd L N d e)
    {X : List (Term × Term)} (hX : HashD N (· ∈ L) (.map X)) {el : Bool} (kf : KeyedF (Keyed d) el X)
    (keys : ∀ q, (mapLookup X q).isSome → q = .atom "bitmap" ∨ q = .atom "atom" ∨ q = .atom "fun" ∨
      q = .atom "list" ∨ q = .atom "tuple" ∨ q = .atom "map")
    (bitmap : ∀ w, mapLookup X (.atom "bitmap") = some w → ∃ b : Nat, w = .integer b ∧ 1 ≤ b ∧ b ≤ 255)
    (atom : ∀ w, mapLookup X (.atom "atom") = some w → AtomField w)
    (atomUnion : ∀ S, mapLookup X (.atom "atom") = some (.tuple #[.atom "union", .map S]) → S ≠ [])
    (funs : ∀ w, mapLookup X (.atom "fun") = some w → FunA (TDA Nd L N d) w)
    (lists : ∀ w, mapLookup X (.atom "list") = some w → LField E w)
    (tuples : ∀ w, mapLookup X (.atom "tuple") = some w → TupleField E w)
    (maps : ∀ w, mapLookup X (.atom "map") = some w → MapField E w) :
    DescrC (FunA (TDA Nd L N d)) (TField (TDA Nd L N d)) (LF (TDA Nd L N d)) (MField (TDA Nd L N d)) X := by
  refine ⟨fun q hq => ?_, fun name w h => ?_⟩
  · rcases keys q hq with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, by simp [names], rfl⟩
  · have hw := hashD_of_lookup hX h
    rcases keys (.atom name) (by rw [h]; rfl) with e | e | e | e | e | e <;> simp only [Term.atom.injEq] at e <;>
      subst e
    · exact Or.inl ⟨rfl, bitmap w h⟩
    · obtain ⟨p, S, rfl, set⟩ := atom w h
      exact Or.inr (Or.inl ⟨rfl, ⟨p, S, rfl, set⟩, atom_nonempty p S fun hp => atomUnion S (by subst hp; simpa using h)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, funs w h⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, lf_of conv (tda_term d) (lists w h)
        (allLits_and2 (fun t a b => hashD_lq t a b) w (kf.lists w h) (hashD_allLits w hw))⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, tfield_of conv (tuples w h)
        (allLits_and2 (fun t a b => hashD_tq t a b) w (kf.tuples w h) (hashD_allLits w hw))⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, mfield_of conv (maps w h)
        (allLits_and2 (fun t a b => hashD_mq t a b) w (kf.maps w h) (hashD_allLits w hw))⟩))))

/-- Keyed and hashed nested types of a recursive node of the group are types with arrows of the group. -/
theorem nestG_tda {t : Term} (mt : t ∈ Nd) :
    ∀ (d : Nat) (e : Term), NestG t d e → Keyed d e ∧ HashD N (· ∈ L) e → TDA Nd L N d e
  | 0, e, h, ⟨_, he⟩ => tda_zero (e0_eld ⟨he, h.imp id fun (h' : e = t ∧ _) => h'.1 ▸ mt⟩)
  | d + 1, e, h, ⟨k, he⟩ => by
    rcases h with h | ⟨rfl, -⟩
    rotate_left
    · exact tda_mono (Nat.zero_le _) (tda_zero (e0_eld ⟨he, Or.inr mt⟩))
    rcases h with rfl | ⟨X, rfl, v⟩
    · exact tda_term _
    obtain ⟨X', e, kf⟩ := (k.resolve_left (by simp)).resolve_left (by simp)
    simp only [Term.map.injEq] at e
    subst e
    exact tda_map (descrC_tda (nestG_tda mt d) he kf v.keys v.bitmap v.atom v.atomUnion
      (fun w hw => funA_of (nestG_tda mt d) (v.funs w hw) (hashD_funK (kf.funs rfl w hw) (hashD_of_lookup he hw)))
      v.lists v.tuples v.maps) he

end

/-! What the input predicates of the laws accept with a recursive node. -/

section
variable {t : Term}

/-- The types `negatable?/2` accepts with a recursive node. -/
theorem negatable_group (ct : Canonical t) (depth : Nat) (descr : Term) (cd : Canonical descr)
    (valid : «negatable?/2» descr (.tuple #[.integer depth, t]) = .ok Term.true) :
    descr = .atom "term" ∨ ∃ X, descr = .map X ∧ Negatable (NestG t depth) X := by
  cases descr
  case atom name =>
    by_cases top : name = "term"
    · exact Or.inl (by rw [top])
    · simp [«negatable?/2», top] at valid
  all_goals try (simp [«negatable?/2»] at valid; done)
  rename_i X
  refine Or.inr ?_
  simp [«negatable?/2», Term.true] at valid
  simp only [Erlang.maps.«to_list/1», Lynx.Except.ok_bind] at valid
  have each := negatable_fields_spec (nested_spec_group t ct depth) (mapEntries X)
    (fun q mq => (canon_map cd q (mem_of_mem_mapEntries mq)).2) valid
  have entry (q w : Term) (lookup : mapLookup X q = some w) :
      ∃ p ∈ mapEntries X, compareExact (fuel q p.1) q p.1 = .eq ∧ p.2 = w :=
    lookup_found _ q w (by rw [mapLookup_mapEntries]; exact lookup)
  have key : ∀ {q : Term} {name : String}, compareExact (fuel q (.atom name)) q (.atom name) = .eq → q = .atom name :=
    fun e => (compareExact_eq_atom _ _).mp e
  refine ⟨X, rfl, ⟨fun q some => ?_, fun w lookup => ?_, fun w lookup => ?_, fun S lookup => ?atomU,
    fun w lookup => ?_, fun w lookup => ?_, fun w lookup => ?_, fun w lookup => ?_, fun w lookup => ?_⟩⟩
  case atomU =>
    obtain ⟨p, mp, qp, e⟩ := entry _ _ lookup
    rcases each p mp with ⟨k, f⟩ | ⟨k, f⟩ | ⟨k, f⟩ | ⟨k, f⟩ | ⟨k, f⟩ | ⟨k, f⟩ <;> rw [k] at qp <;>
      first | exact f.2 S e | (simp at qp)
  · obtain ⟨w, lookup⟩ := Option.isSome_iff_exists.mp some
    obtain ⟨p, mp, qp, -⟩ := entry q w lookup
    rcases each p mp with ⟨k, -⟩ | ⟨k, -⟩ | ⟨k, -⟩ | ⟨k, -⟩ | ⟨k, -⟩ | ⟨k, -⟩ <;> rw [k] at qp <;> simp [key qp]
  all_goals
    obtain ⟨p, mp, qp, rfl⟩ := entry _ w lookup
    rcases each p mp with ⟨k, f⟩ | ⟨k, f⟩ | ⟨k, f⟩ | ⟨k, f⟩ | ⟨k, f⟩ | ⟨k, f⟩ <;> rw [k] at qp <;>
      first | exact f | exact f.1 | exact f.2 | (simp at qp)

/-- The types `opt_negatable?/2` accepts with a recursive node: keyed negatable types. -/
theorem opt_negatable_group (ct : Canonical t) (n : Nat) (descr : Term)
    (h : «opt_negatable?/2» descr (.tuple #[.integer n, t]) = .ok Term.true) (cd : Canonical descr) :
    descr = .atom "term" ∨ ∃ X, descr = .map X ∧ Negatable (NestG t n) X ∧ KeyedF (Keyed n) Bool.false X := by
  unfold «opt_negatable?/2» at h
  split at h
  · exact Or.inl rfl
  · rename_i d nn notTerm heq
    obtain ⟨rfl, rfl⟩ : d = .integer n ∧ nn = t := by simp at heq; exact ⟨heq.1.symm, heq.2.symm⟩
    simp only [Term.true, Lynx.Except.andAlso_eq_true] at h
    obtain ⟨hn, hk⟩ := h
    rcases negatable_group ct n _ cd hn with rfl | ⟨X, rfl, v⟩
    · exact (notTerm rfl).elim
    · exact Or.inr ⟨X, rfl, v, keyedF_of (keyed_spec n) Bool.false X (by simpa [boolAtom] using hk)⟩
  · simp at h

/-- The function fields `arrows?/2` accepts with a recursive node: keyed nested arrows. -/
theorem arrows_fun_group (ct : Canonical t) (n : Nat) {X : List (Term × Term)} (cX : Canonical (.map X))
    (h : «arrows?/2» (.map X) (.tuple #[.integer n, t]) = .ok (.atom "true")) {w : Term}
    (hw : mapLookup X (.atom "fun") = some w) : FField (NestG t n) w ∧ FunK (Keyed n) w := by
  have cw : Canonical w := by
    obtain ⟨e, me, -, rfl⟩ := lookup_found _ _ _ (by rw [mapLookup_mapEntries]; exact hw)
    exact (canon_map cX e (mem_of_mem_mapEntries me)).2
  unfold «arrows?/2» at h
  simp only [getMapKeys_single, hw] at h
  obtain ⟨hn, hk⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp h
  have ff : FField (NestG t n) w := by
    rcases nested_field_spec (nested_spec_group t ct n) _ _ cw hn with
      ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, ff⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
    all_goals first | exact ff | simp at e
  have fq := keyed_fields_spec (keyed_spec n) Bool.true [(.atom "fun", w)] (by simpa [Term.list, boolAtom] using hk)
    _ (List.mem_singleton_self _)
  exact ⟨ff, fq.1 rfl rfl⟩

/-- The static types of the laws with a recursive node, when hashed under the invariant of the node's group, are
types with arrows of the group one level deeper than their depth: the top type or static maps. -/
theorem arrows_static_tda {Nd L : List Term} {N : Nat} (ct : Canonical t) (mt : t ∈ Nd) (n : Nat) {a : Term}
    (h : «arrows_static?/2» a (.tuple #[.integer n, t]) = .ok (.atom "true")) (ca : Canonical a)
    (ha : HashD N (· ∈ L) a) :
    TDA Nd L N (n + 1) a ∧ (a = .atom "term" ∨ ∃ A, a = .map A ∧ mapLookup A (.atom "dynamic") = none) := by
  unfold «arrows_static?/2» at h
  simp only [Lynx.Except.andAlso_eq_true] at h
  rcases opt_negatable_group ct n a (by simpa [Term.true] using h.1) ca with rfl | ⟨X, rfl, v, kf⟩
  · exact ⟨tda_term _, Or.inl rfl⟩
  refine ⟨tda_map (descrC_tda (nestG_tda mt n) ha kf v.keys v.bitmap v.atom v.atomUnion (fun w hw => ?_)
    v.lists v.tuples v.maps) ha, Or.inr ⟨X, rfl, v.static⟩⟩
  obtain ⟨ff, fk⟩ := arrows_fun_group ct n ca h.2 hw
  exact funA_of (nestG_tda mt n) ff (hashD_funK fk (hashD_of_lookup ha hw))

/-- The gradual types of the laws: static types, or maps whose static part and dynamic part are static types, the
static part included in the dynamic part, as `empty?/1` checks it. -/
theorem arrows_gradual_parts {m n : Nat} {a : Term}
    (h : «arrows_gradual?/2» (D m) a (.tuple #[.integer n, t]) = .ok (.atom "true")) :
    «arrows_static?/2» a (.tuple #[.integer n, t]) = .ok (.atom "true") ∨
    ∃ X Dy, a = .map X ∧ mapLookup X (.atom "dynamic") = some Dy ∧
      «arrows_static?/2» (.map (rmDyn X)) (.tuple #[.integer n, t]) = .ok (.atom "true") ∧
      «arrows_static?/2» Dy (.tuple #[.integer n, t]) = .ok (.atom "true") ∧
      (Elixir.Module.Types.Descr.«bare_difference/2» (D m) (.map (rmDyn X)) Dy).bind
        (Elixir.Module.Types.Descr.«empty?/1» (D m)) = .ok (.atom "true") := by
  unfold «arrows_gradual?/2» at h
  cases a with
  | map X =>
    cases hD : mapLookup X (.atom "dynamic") with
    | none => simp [getMapKeys_single, hD] at h; exact Or.inl h
    | some Dy =>
      simp only [getMapKeys_single, hD, Option.toList, Erlang.maps.«remove/2», Lynx.Except.ok_bind,
        Lynx.Except.andAlso_eq_true, equalExact_eq_decide] at h
      obtain ⟨⟨hS, hDy⟩, hI⟩ := h
      rw [← rmDyn] at hI hS
      exact Or.inr ⟨X, Dy, rfl, hD, hS, hDy, hI⟩
  | _ => simp at h; exact Or.inl h

end

/-! The public checks on the types with arrows of a group, at the empty seen set. -/

/-- The values of a type with arrows of depth `d` of a group. -/
abbrev GDen (Nd L : List Term) (N d : Nat) (a : Term) (w : GW) : Prop := gdw (TDA Nd L N d) Nd nodeExp a w

/-- Inclusion of the values of types with arrows of depth `d` of a group. -/
def GSub (Nd L : List Term) (N d : Nat) (a b : Term) : Prop := ∀ w, GDen Nd L N d a w → GDen Nd L N d b w

/-- What the laws need of a group at a depth: its types with arrows run and are exact at the empty seen set, the
unfolded top type is one of them, and the deep invariant bounds the hashes the plain operations create. -/
structure GPkg (Nd L : List Term) (N d K : Nat) : Prop where
  gc : GClass (FunA (TDA Nd L N d)) Nd (TDA Nd L N d) nodeExp K
  ex : ExactA Nd L N d nodeExp d K []
  tyT : ∀ T, Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T) → TDA Nd L N d (.map T)
  hN : 2 ^ 32 ≤ N
  leaf : ∀ v, Elixir.Module.Types.Descr.«bdd_leaf_new/2» (.atom "open") (Term.list [.atom "term"]) = .ok v → v ∈ L

/-- The nodes `recursive_node?/1` accepts have groups whose types with arrows of every depth, under a deep invariant
covering the terms `extra`, are exact at the empty seen set. -/
theorem recursive_group_pkg {e : Term} (ce : Canonical e) (h : «recursive_node?/1» e = .ok Term.true)
    (extra : List Term) :
    ∃ (Nd L : List Term) (N : Nat), e ∈ Nd ∧ (∀ t ∈ extra, HashD N (· ∈ L) t) ∧ ∀ d, ∃ K, GPkg Nd L N d K := by
  obtain ⟨k, n, S, A, rfl, env, hn, dis⟩ := recursive_node_spec ce h
  obtain ⟨L₀, N, g₀, hx⟩ := group_ok_ext (k := k) env hn extra
  obtain ⟨g, dc⟩ := group_dom g₀
  have no := nodesOk_of env hn dis g
  refine ⟨groupNodes k S A n, L₀ ++ domLits L₀, N, root_mem,
    fun t mt => closed_mono (fun x m => List.mem_append_left _ m) (Nat.le_refl _) (hx t mt), fun d => ?_⟩
  obtain ⟨K, ex⟩ := claim_all g no dc d (Nat.le_refl d)
  obtain ⟨K', gcs⟩ := gclassA_uniform g no d
  refine ⟨K + K', (gcs d (Nat.le_refl _)).monoK (by omega), (ex [] (invA_nil d)).mono (by omega), fun T t => ?_,
    g.hN, g.leaf⟩
  exact tda_mono (Nat.zero_le d) (tda_zero (td_tyT g no 0 T t))

/-! Semantic classes with exact checks at the empty seen set, for gradual types over them. -/

/-- A semantic class of a group whose checks with no seen set are exact, from call depth `K`. -/
structure SPkg (Fn : Term → Prop) (Nd : List Term) (Ty : Term → Prop) (exp : Term → Term) (K : Nat) : Prop where
  gc : GClass Fn Nd Ty exp K
  tyT : ∀ T, Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T) → Ty (.map T)
  empty : ∀ {a : Term} {m : Nat} {b : Bool}, Ty a → K ≤ m →
    Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map []) = .ok (boolAtom b) →
    (b = Bool.true ↔ ∀ w, ¬gdw Ty Nd exp a w)
  esub : ∀ {a b : Term} {m : Nat} {s : Bool}, Ty a → Ty b → K ≤ m →
    Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D m) a b (.map []) = .ok (boolAtom s) →
    (s = Bool.true ↔ ∀ w, gdw Ty Nd exp a w → gdw Ty Nd exp b w)
  sub3 : ∀ {a b : Term} {m : Nat} {s : Bool}, Ty a → Ty b → K ≤ m →
    Elixir.Module.Types.Descr.«subtype?/3» (D m) a b (.map []) = .ok (boolAtom s) →
    (s = Bool.true ↔ ∀ w, gdw Ty Nd exp a w → gdw Ty Nd exp b w)

/-! Gradual types over a semantic class with exact checks. -/

abbrev TDen (Nd : List Term) (Ty : Term → Prop) (a : Term) (w : GW) : Prop := gdw Ty Nd nodeExp a w

def TSub (Nd : List Term) (Ty : Term → Prop) (a b : Term) : Prop := ∀ w, TDen Nd Ty a w → TDen Nd Ty b w

/-- Gradual types over a class: the top type or static maps of the class, or maps whose static part and dynamic part
are types of the class, the static part holding values of the dynamic one only, and the dynamic part the top type or a
map. -/
def GGT (Nd : List Term) (Ty : Term → Prop) (a : Term) : Prop :=
  (Ty a ∧ (a = .atom "term" ∨ ∃ A, a = .map A ∧ mapLookup A (.atom "dynamic") = none)) ∨
  ∃ X Dy, a = .map X ∧ mapLookup X (.atom "dynamic") = some Dy ∧ Ty (.map (rmDyn X)) ∧
    Ty Dy ∧ TSub Nd Ty (.map (rmDyn X)) Dy ∧ (Dy = .atom "term" ∨ ∃ B, Dy = .map B)

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {K : Nat} (sp : SPkg Fn Nd Ty nodeExp K)
include sp


theorem g_sub3T {a b : Term} (ha : Ty a) (hb : Ty b) {m : Nat} (hm : K ≤ m) :
    Elixir.Module.Types.Descr.«subtype?/3» (D m) a b (.map []) = .ok (boolAtom (bp (TSub Nd Ty a b))) := by
  obtain ⟨s, hs⟩ := sp.gc.ops.gsub ha hb []
  rw [hs m hm, bool_bp (sp.sub3 ha hb hm (hs m hm))]
  rfl

theorem g_esubT {a b : Term} (ha : Ty a) (hb : Ty b) {m : Nat} (hm : K ≤ m) :
    Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D m) a b (.map []) =
      .ok (boolAtom (bp (TSub Nd Ty a b))) := by
  obtain ⟨s, hs⟩ := sp.gc.ops.sub ha hb []
  rw [hs m hm, bool_bp (sp.esub ha hb hm (hs m hm))]
  rfl

theorem g_sstatT {a b : Term} (ha : Ty a) (hb : Ty b) {m : Nat} (hm : K ≤ m) :
    Elixir.Module.Types.Descr.«subtype_static?/3» (D m) a b (.map []) = .ok (boolAtom (bp (TSub Nd Ty a b))) := by
  rw [Elixir.Module.Types.Descr.«subtype_static?/3».eq_def]
  by_cases same : compareExact (fuel b a) b a = .eq
  · have c := compare_eq_of_compareExact_eq _ _ same
    rw [bp_true.mpr (show TSub Nd Ty a b from fun w h => gdw_resp sp.gc hb ha c w h)]
    simp [Erlang.erlang.«=:=/2», same]
  · simp [Erlang.erlang.«=:=/2», same, g_esubT sp ha hb hm]

theorem g_emptyT {a : Term} (ha : Ty a) {m : Nat} (hm : K ≤ m) :
    Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map []) =
      .ok (boolAtom (bp (∀ w, ¬TDen Nd Ty a w))) := by
  obtain ⟨s, hs⟩ := sp.gc.ops.empty ha []
  rw [hs m hm, bool_bp (sp.empty ha hm (hs m hm))]

theorem g_empty1T {a : Term} (ha : Ty a) {m : Nat} (hm : K ≤ m) :
    Elixir.Module.Types.Descr.«empty?/1» (D m) a = .ok (boolAtom (bp (∀ w, ¬TDen Nd Ty a w))) := by
  rcases sp.gc.cases ha with rfl | mn | ⟨A, rfl, -⟩
  · rw [empty1_term, bp_false.mpr fun h => h ⟨.atm .nil, wf_atm _⟩ ((tyBase sp.gc).den_term _)]
    rfl
  · obtain ⟨k, x, S, rfl⟩ := sp.gc.shape _ mn
    rw [empty1_triple]; exact g_emptyT sp ha hm
  · rw [empty1_map]; exact g_emptyT sp ha hm

/-- Types with arrows equal by comparison hold the same values. -/
theorem g_respT {a b : Term} (ha : Ty a) (hb : Ty b)
    (c : Term.compare (Term.fuel a b) a b = .eq) (w : GW) : TDen Nd Ty a w ↔ TDen Nd Ty b w :=
  ⟨fun h => gdw_resp sp.gc hb ha (Term.compare_eq_symm c) w h, fun h => gdw_resp sp.gc ha hb c w h⟩

/-- Maps hold the values of their fields other than the dynamic part. -/
theorem gdw_rmDynT (X : List (Term × Term)) (w : GW) :
    TDen Nd Ty (.map (rmDyn X)) w ↔ TDen Nd Ty (.map X) w := by
  dsimp only [TDen]
  rw [gdw_map_iff sp.gc, gdw_map_iff sp.gc, lookup_rmDyn_name X (names_ne_dyn (gptW _ _ _ w).2.1)]

/-- Gradual maps equal by comparison hold the same values in their static parts. -/
theorem gdw_lower_congrT {X Y : List (Term × Term)} (hX : Ty (.map (rmDyn X)))
    (hY : Ty (.map (rmDyn Y)))
    (c : Term.compare (Term.fuel (.map X) (.map Y)) (.map X) (.map Y) = .eq) (w : GW) :
    TDen Nd Ty (.map (rmDyn X)) w ↔ TDen Nd Ty (.map (rmDyn Y)) w := by
  obtain ⟨X', eX, sX⟩ : ∃ M, Term.map (rmDyn X) = .map M ∧
      DescrC (Fn) (TField (Ty)) (LF (Ty)) (MField (Ty)) M := by
    rcases sp.gc.cases hX with h | mn | h
    · cases h
    · exact absurd mn (map_notin sp.gc _)
    · exact h
  obtain ⟨Y', eY, sY⟩ : ∃ M, Term.map (rmDyn Y) = .map M ∧
      DescrC (Fn) (TField (Ty)) (LF (Ty)) (MField (Ty)) M := by
    rcases sp.gc.cases hY with h | mn | h
    · cases h
    · exact absurd mn (map_notin sp.gc _)
    · exact h
  simp only [Term.map.injEq] at eX eY
  dsimp only [TDen]
  rw [gdw_map_iff sp.gc, gdw_map_iff sp.gc]
  have ne := names_ne_dyn (gptW (Ty) Nd nodeExp w).2.1
  rw [lookup_rmDyn_name X ne, lookup_rmDyn_name Y ne]
  have rel := lookup_rel_cmp c (.atom (gptW (Ty) Nd nodeExp w).1.1)
  cases hx : mapLookup X (.atom (gptW (Ty) Nd nodeExp w).1.1) <;>
    cases hy : mapLookup Y (.atom (gptW (Ty) Nd nodeExp w).1.1) <;> rw [hx, hy] at rel <;> cases rel
  rename_i x y cmp
  have fx := sX.fields _ x (by rw [← eX, lookup_rmDyn_name X ne]; exact hx)
  have fy := sY.fields _ y (by rw [← eY, lookup_rmDyn_name Y ne]; exact hy)
  rw [fieldC_congr (FV := FVal (Ty) (gdw (Ty) Nd nodeExp)) (kindsCongr _ _ tlw)
    (fun f => sp.gc.fn.ops.funF f) fx fy cmp _ (gptW _ _ _ w).2.2]

end

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {K : Nat}


theorem GGT.lo {a : Term} (ga : GGT Nd Ty a) : Ty (lower a) := by
  rcases ga with ⟨ha, rfl | ⟨A, rfl, sA⟩⟩ | ⟨X, Dy, rfl, hD, hX, -, -⟩
  · exact ha
  · simpa [lower, rmDyn_static sA] using ha
  · exact hX

theorem GGT.up {a : Term} (ga : GGT Nd Ty a) : Ty (upper a) := by
  rcases ga with ⟨ha, rfl | ⟨A, rfl, sA⟩⟩ | ⟨X, Dy, rfl, hD, -, hDy, -⟩
  · exact ha
  · simpa [upper, sA] using ha
  · rw [upper_dyn hD]; exact hDy

theorem GGT.inv {a : Term} (ga : GGT Nd Ty a) : TSub Nd Ty (lower a) (upper a) := by
  rcases ga with ⟨ha, rfl | ⟨A, rfl, sA⟩⟩ | ⟨X, Dy, rfl, hD, -, -, inv, -⟩
  · exact fun _ h => h
  · simp only [lower, upper, rmDyn_static sA, sA, Option.getD_none]; exact fun _ h => h
  · rw [upper_dyn hD]; exact inv

theorem GGT.shape {a : Term} (ga : GGT Nd Ty a) : a = .atom "term" ∨ ∃ X, a = .map X := by
  rcases ga with ⟨-, rfl | ⟨A, rfl, -⟩⟩ | ⟨X, Dy, rfl, -⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨A, rfl⟩
  · exact Or.inr ⟨X, rfl⟩


variable (sp : SPkg Fn Nd Ty nodeExp K)
include sp


/-- Gradual types of a group equal by comparison have the same bounds. -/
theorem gg_congrT {a b : Term} (ga : GGT Nd Ty a) (gb : GGT Nd Ty b)
    (c : Term.compare (Term.fuel a b) a b = .eq) (w : GW) :
    (TDen Nd Ty (lower a) w ↔ TDen Nd Ty (lower b) w) ∧
      (TDen Nd Ty (upper a) w ↔ TDen Nd Ty (upper b) w) := by
  rcases ga.shape with rfl | ⟨X, rfl⟩ <;> rcases gb.shape with rfl | ⟨Y, rfl⟩
  · exact ⟨Iff.rfl, Iff.rfl⟩
  · rw [compare_step] at c; simp [Compare.compareStep] at c
  · rw [compare_step] at c; simp [Compare.compareStep] at c
  · have rel := lookup_rel_cmp c (.atom "dynamic")
    cases hx : mapLookup X (.atom "dynamic") <;> cases hy : mapLookup Y (.atom "dynamic") <;> rw [hx, hy] at rel <;>
      cases rel
    · have lx := ga.lo; have ly := gb.lo
      simp only [lower, upper, rmDyn_static hx, rmDyn_static hy, hx, hy, Option.getD_none] at lx ly ⊢
      exact ⟨g_respT sp lx ly c w, g_respT sp lx ly c w⟩
    · rename_i x y cmp
      have ux := ga.up; have uy := gb.up
      rw [upper_dyn hx] at ux ⊢; rw [upper_dyn hy] at uy ⊢
      exact ⟨gdw_lower_congrT sp ga.lo gb.lo c w, g_respT sp ux uy cmp w⟩

/-- Gradual subtyping on maps of a group compares both bounds exactly. -/
theorem gg_sub_mapsT {X Y : List (Term × Term)} (gX : GGT Nd Ty (.map X)) (gY : GGT Nd Ty (.map Y))
    {m : Nat} (hm : K ≤ m) :
    Elixir.Module.Types.Descr.«subtype?/2» (D m) (.map X) (.map Y) =
      .ok (boolAtom (bp (TSub Nd Ty (lower (.map X)) (lower (.map Y)) ∧
        TSub Nd Ty (upper (.map X)) (upper (.map Y))))) := by
  have iX := gX.inv
  have iY := gY.inv
  have lX := gX.lo
  have lY := gY.lo
  have uX := gX.up
  have uY := gY.up
  cases hx : mapLookup X (.atom "dynamic") with
  | none =>
    have eX : lower (.map X) = .map X := by simp [lower, rmDyn_static hx]
    have eX' : upper (.map X) = .map X := by simp [upper, hx]
    rw [eX] at lX iX ⊢; rw [eX'] at iX ⊢
    cases hy : mapLookup Y (.atom "dynamic") with
    | none =>
      have eY : lower (.map Y) = .map Y := by simp [lower, rmDyn_static hy]
      have eY' : upper (.map Y) = .map Y := by simp [upper, hy]
      rw [eY] at lY ⊢; rw [eY']
      rw [sub2_eq, g_sub3T sp lX lY hm, bp_congr (and_self_iff (a := TSub Nd Ty (.map X) (.map Y))).symm]
    | some Dy =>
      have run := g_sstatT sp lX lY hm
      have e : TSub Nd Ty (.map X) (lower (.map Y)) ∧ TSub Nd Ty (.map X) (upper (.map Y)) ↔
          TSub Nd Ty (.map X) (lower (.map Y)) := ⟨fun h => h.1, fun h => ⟨h, fun v hv => iY v (h v hv)⟩⟩
      rw [bp_congr e]
      simp only [lower] at run ⊢
      unfold Elixir.Module.Types.Descr.«subtype?/2» Elixir.Module.Types.Descr.«subtype?/3»
      simp [unfold_map, Erlang.erlang.«is_map_key/2», hx, hy, any_key, Lynx.Except.andAlso,
        Erlang.erlang.«not/1», Erlang.erlang.«/=/2», Erlang.maps.«remove/2»]
      simpa [rmDyn] using run
  | some Dx =>
    cases hy : mapLookup Y (.atom "dynamic") with
    | none =>
      have eY : lower (.map Y) = .map Y := by simp [lower, rmDyn_static hy]
      have eY' : upper (.map Y) = .map Y := by simp [upper, hy]
      rw [eY] at lY ⊢; rw [eY']
      rw [upper_dyn hx] at uX iX ⊢
      have run := g_sstatT sp uX lY hm
      have e : TSub Nd Ty (lower (.map X)) (.map Y) ∧ TSub Nd Ty Dx (.map Y) ↔ TSub Nd Ty Dx (.map Y) :=
        ⟨fun h => h.2, fun h => ⟨fun v hv => h v (iX v hv), h⟩⟩
      rw [bp_congr e]
      unfold Elixir.Module.Types.Descr.«subtype?/2» Elixir.Module.Types.Descr.«subtype?/3»
      simp [unfold_map, Erlang.erlang.«is_map_key/2», hx, hy, any_key, Lynx.Except.andAlso,
        Erlang.erlang.«not/1», Erlang.erlang.«/=/2», map_get_dyn hx, run]
    | some Dy =>
      rw [upper_dyn hx] at uX
      rw [upper_dyn hy] at uY
      have r₁ := g_esubT sp uX uY hm
      have r₂ := g_esubT sp lX lY hm
      rw [upper_dyn hx, upper_dyn hy]
      simp only [lower] at r₂ ⊢
      unfold Elixir.Module.Types.Descr.«subtype?/2» Elixir.Module.Types.Descr.«subtype?/3»
      simp [unfold_map, Erlang.erlang.«is_map_key/2», hx, hy, any_key, Lynx.Except.andAlso,
        Erlang.erlang.«not/1», Erlang.erlang.«/=/2»]
      rw [Elixir.Module.Types.Descr.«subtype_static?/3».eq_def]
      by_cases sm : compareExact (fuel (.map Y) (.map X)) (.map Y) (.map X) = .eq
      · have cg := gg_congrT sp gY gX (compare_eq_of_compareExact_eq _ _ sm)
        have P : TSub Nd Ty (.map (rmDyn X)) (.map (rmDyn Y)) ∧ TSub Nd Ty Dx Dy := by
          refine ⟨fun w h => (cg w).1.mpr h, fun w h => ?_⟩
          have := (cg w).2.mpr (by rw [upper_dyn hx]; exact h)
          rwa [upper_dyn hy] at this
        simp [Erlang.erlang.«=:=/2», sm, bp_true.mpr P]
      · simp [Erlang.erlang.«=:=/2», sm]
        rw [Elixir.Module.Types.Descr.«empty_difference_subtype?/3».eq_def]
        simp [getMapKeys_single, hx, hy, r₁, Erlang.maps.«remove/2», Lynx.Except.andAlso]
        rw [← rmDyn, ← rmDyn, r₂]
        by_cases h₁ : TSub Nd Ty Dx Dy <;> by_cases h₂ : TSub Nd Ty (.map (rmDyn X)) (.map (rmDyn Y)) <;>
          simp [h₁, h₂, boolAtom]

omit sp in
theorem gsub_congrT {x x' y y' : Term} (hx : ∀ w, TDen Nd Ty x w ↔ TDen Nd Ty x' w)
    (hy : ∀ w, TDen Nd Ty y w ↔ TDen Nd Ty y' w) : TSub Nd Ty x y ↔ TSub Nd Ty x' y' :=
  ⟨fun h w hw => (hy w).mp (h w ((hx w).mpr hw)), fun h w hw => (hy w).mpr (h w ((hx w).mp hw))⟩

/-- Gradual subtyping of a group compares both bounds exactly. -/
theorem gg_subT {a b : Term} (ga : GGT Nd Ty a) (gb : GGT Nd Ty b) {m : Nat} (hm : K ≤ m) :
    Elixir.Module.Types.Descr.«subtype?/2» (D m) a b =
      .ok (boolAtom (bp (TSub Nd Ty (lower a) (lower b) ∧ TSub Nd Ty (upper a) (upper b)))) := by
  obtain ⟨T, term, -, -, -, sT⟩ := unfolded_term_fields
  have gT : GGT Nd Ty (.map T) := Or.inl ⟨sp.tyT T term, Or.inr ⟨T, rfl, sT⟩⟩
  have lT : ∀ w, TDen Nd Ty (lower (.map T)) w ↔ TDen Nd Ty (lower (.atom "term")) w := fun w => by
    rw [show lower (.map T) = .map T by simp [lower, rmDyn_static sT]]
    exact ⟨fun _ => (tyBase sp.gc).den_term w, fun _ => (gdw_unfolded_term sp.gc term w).1⟩
  have uT : ∀ w, TDen Nd Ty (upper (.map T)) w ↔ TDen Nd Ty (upper (.atom "term")) w := fun w => by
    rw [show upper (.map T) = .map T by simp [upper, sT]]
    exact ⟨fun _ => (tyBase sp.gc).den_term w, fun _ => (gdw_unfolded_term sp.gc term w).1⟩
  have fin : ∀ {P Q : Prop}, (P ↔ Q) → Except.ok (ε := Exception) (boolAtom (bp P)) = .ok (boolAtom (bp Q)) :=
    fun h => by rw [bp_congr h]
  rcases ga.shape with rfl | ⟨X, rfl⟩ <;> rcases gb.shape with rfl | ⟨Y, rfl⟩
  · rw [subtype_term_l term, subtype_term_r term, gg_sub_mapsT sp gT gT hm]
    exact fin (and_congr (gsub_congrT lT lT) (gsub_congrT uT uT))
  · rw [subtype_term_l term, gg_sub_mapsT sp gT gb hm]
    exact fin (and_congr (gsub_congrT lT fun _ => Iff.rfl) (gsub_congrT uT fun _ => Iff.rfl))
  · rw [subtype_term_r term, gg_sub_mapsT sp ga gT hm]
    exact fin (and_congr (gsub_congrT (fun _ => Iff.rfl) lT) (gsub_congrT (fun _ => Iff.rfl) uT))
  · exact gg_sub_mapsT sp ga gb hm

/-- `equal?/2` on gradual types of a group checks subtyping both ways. -/
theorem gg_equalT {a b : Term} (ga : GGT Nd Ty a) (gb : GGT Nd Ty b) {m : Nat} (hm : K ≤ m) :
    Elixir.Module.Types.Descr.«equal?/2» (D m) a b =
      .ok (boolAtom (bp (TSub Nd Ty (lower a) (lower b) ∧ TSub Nd Ty (upper a) (upper b)) &&
        bp (TSub Nd Ty (lower b) (lower a) ∧ TSub Nd Ty (upper b) (upper a)))) := by
  have r₁ := gg_subT sp ga gb hm
  have r₂ := gg_subT sp gb ga hm
  by_cases c : Term.compare (Term.fuel a b) a b = .eq
  · have cg := gg_congrT sp ga gb c
    rw [bp_true.mpr ⟨fun v => (cg v).1.mp, fun v => (cg v).2.mp⟩,
      bp_true.mpr ⟨fun v => (cg v).1.mpr, fun v => (cg v).2.mpr⟩]
    simp [Elixir.Module.Types.Descr.«equal?/2», Lynx.Except.orElse, Erlang.erlang.«==/2», c, Term.true]
  · simp [Elixir.Module.Types.Descr.«equal?/2», Lynx.Except.orElse, Lynx.Except.andAlso, Erlang.erlang.«==/2», c,
      Term.false, r₁, r₂]
    cases bp (TSub Nd Ty (lower a) (lower b) ∧ TSub Nd Ty (upper a) (upper b)) <;> rfl

end

/-- The types with arrows of a group of a package form a semantic class with exact checks. -/
theorem GPkg.sp {Nd L : List Term} {N d K : Nat} (pk : GPkg Nd L N d K) :
    SPkg (FunA (TDA Nd L N d)) Nd (TDA Nd L N d) nodeExp K :=
  ⟨pk.gc, pk.tyT, fun ha hm run => pk.ex.1.empty ha rfl hm run, fun ha hb hm run => pk.ex.1.sub ha hb rfl hm run,
    fun ha hb hm run => pk.ex.2.2 ha hb hm run⟩

section
variable {Nd L : List Term} {N d K : Nat} (pk : GPkg Nd L N d K)
include pk

theorem g_sub3 {a b : Term} (ha : TDA Nd L N d a) (hb : TDA Nd L N d b) {m : Nat} (hm : K ≤ m) :
    Elixir.Module.Types.Descr.«subtype?/3» (D m) a b (.map []) = .ok (boolAtom (bp (GSub Nd L N d a b))) :=
  g_sub3T pk.sp ha hb hm

theorem g_esub {a b : Term} (ha : TDA Nd L N d a) (hb : TDA Nd L N d b) {m : Nat} (hm : K ≤ m) :
    Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D m) a b (.map []) =
      .ok (boolAtom (bp (GSub Nd L N d a b))) :=
  g_esubT pk.sp ha hb hm

theorem g_sstat {a b : Term} (ha : TDA Nd L N d a) (hb : TDA Nd L N d b) {m : Nat} (hm : K ≤ m) :
    Elixir.Module.Types.Descr.«subtype_static?/3» (D m) a b (.map []) = .ok (boolAtom (bp (GSub Nd L N d a b))) :=
  g_sstatT pk.sp ha hb hm

theorem g_empty {a : Term} (ha : TDA Nd L N d a) {m : Nat} (hm : K ≤ m) :
    Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map []) =
      .ok (boolAtom (bp (∀ w, ¬GDen Nd L N d a w))) :=
  g_emptyT pk.sp ha hm

theorem g_empty1 {a : Term} (ha : TDA Nd L N d a) {m : Nat} (hm : K ≤ m) :
    Elixir.Module.Types.Descr.«empty?/1» (D m) a = .ok (boolAtom (bp (∀ w, ¬GDen Nd L N d a w))) :=
  g_empty1T pk.sp ha hm

/-- Types with arrows equal by comparison hold the same values. -/
theorem g_resp {a b : Term} (ha : TDA Nd L N d a) (hb : TDA Nd L N d b)
    (c : Term.compare (Term.fuel a b) a b = .eq) (w : GW) : GDen Nd L N d a w ↔ GDen Nd L N d b w :=
  g_respT pk.sp ha hb c w

/-- Maps hold the values of their fields other than the dynamic part. -/
theorem gdw_rmDyn (X : List (Term × Term)) (w : GW) :
    GDen Nd L N d (.map (rmDyn X)) w ↔ GDen Nd L N d (.map X) w :=
  gdw_rmDynT pk.sp X w

/-- Gradual maps equal by comparison hold the same values in their static parts. -/
theorem gdw_lower_congr {X Y : List (Term × Term)} (hX : TDA Nd L N d (.map (rmDyn X)))
    (hY : TDA Nd L N d (.map (rmDyn Y)))
    (c : Term.compare (Term.fuel (.map X) (.map Y)) (.map X) (.map Y) = .eq) (w : GW) :
    GDen Nd L N d (.map (rmDyn X)) w ↔ GDen Nd L N d (.map (rmDyn Y)) w :=
  gdw_lower_congrT pk.sp hX hY c w

end

/-! Gradual types over the types with arrows of a group. -/

/-- Gradual types of a group: the top type or static maps, or hashed maps whose static part and dynamic part are
types with arrows, the static part holding values of the dynamic one only, and the dynamic part the top type or a
map. -/
def GG (Nd L : List Term) (N d : Nat) (a : Term) : Prop :=
  (TDA Nd L N d a ∧ (a = .atom "term" ∨ ∃ A, a = .map A ∧ mapLookup A (.atom "dynamic") = none)) ∨
  ∃ X Dy, a = .map X ∧ mapLookup X (.atom "dynamic") = some Dy ∧ TDA Nd L N d (.map (rmDyn X)) ∧
    TDA Nd L N d Dy ∧ GSub Nd L N d (.map (rmDyn X)) Dy ∧ HashD N (· ∈ L) (.map X) ∧
    (Dy = .atom "term" ∨ ∃ B, Dy = .map B)

section
variable {Nd L : List Term} {N d K : Nat}

/-- Gradual types of a group are gradual types over its types with arrows. -/
theorem GG.toT {a : Term} (ga : GG Nd L N d a) : GGT Nd (TDA Nd L N d) a :=
  ga.imp id fun ⟨X, Dy, e, hD, hX, hDy, inc, _, sh⟩ => ⟨X, Dy, e, hD, hX, hDy, inc, sh⟩

theorem GG.lo {a : Term} (ga : GG Nd L N d a) : TDA Nd L N d (lower a) :=
  ga.toT.lo

theorem GG.up {a : Term} (ga : GG Nd L N d a) : TDA Nd L N d (upper a) :=
  ga.toT.up

theorem GG.inv {a : Term} (ga : GG Nd L N d a) : GSub Nd L N d (lower a) (upper a) :=
  ga.toT.inv

theorem GG.shape {a : Term} (ga : GG Nd L N d a) : a = .atom "term" ∨ ∃ X, a = .map X :=
  ga.toT.shape

variable (pk : GPkg Nd L N d K)
include pk

/-- Gradual types of a group equal by comparison have the same bounds. -/
theorem gg_congr {a b : Term} (ga : GG Nd L N d a) (gb : GG Nd L N d b)
    (c : Term.compare (Term.fuel a b) a b = .eq) (w : GW) :
    (GDen Nd L N d (lower a) w ↔ GDen Nd L N d (lower b) w) ∧
      (GDen Nd L N d (upper a) w ↔ GDen Nd L N d (upper b) w) :=
  gg_congrT pk.sp ga.toT gb.toT c w

/-- Gradual subtyping on maps of a group compares both bounds exactly. -/
theorem gg_sub_maps {X Y : List (Term × Term)} (gX : GG Nd L N d (.map X)) (gY : GG Nd L N d (.map Y))
    {m : Nat} (hm : K ≤ m) :
    Elixir.Module.Types.Descr.«subtype?/2» (D m) (.map X) (.map Y) =
      .ok (boolAtom (bp (GSub Nd L N d (lower (.map X)) (lower (.map Y)) ∧
        GSub Nd L N d (upper (.map X)) (upper (.map Y))))) :=
  gg_sub_mapsT pk.sp gX.toT gY.toT hm

omit pk in
theorem gsub_congr {x x' y y' : Term} (hx : ∀ w, GDen Nd L N d x w ↔ GDen Nd L N d x' w)
    (hy : ∀ w, GDen Nd L N d y w ↔ GDen Nd L N d y' w) : GSub Nd L N d x y ↔ GSub Nd L N d x' y' :=
  ⟨fun h w hw => (hy w).mp (h w ((hx w).mpr hw)), fun h w hw => (hy w).mpr (h w ((hx w).mp hw))⟩

/-- Gradual subtyping of a group compares both bounds exactly. -/
theorem gg_sub {a b : Term} (ga : GG Nd L N d a) (gb : GG Nd L N d b) {m : Nat} (hm : K ≤ m) :
    Elixir.Module.Types.Descr.«subtype?/2» (D m) a b =
      .ok (boolAtom (bp (GSub Nd L N d (lower a) (lower b) ∧ GSub Nd L N d (upper a) (upper b)))) :=
  gg_subT pk.sp ga.toT gb.toT hm

/-- `equal?/2` on gradual types of a group checks subtyping both ways. -/
theorem gg_equal {a b : Term} (ga : GG Nd L N d a) (gb : GG Nd L N d b) {m : Nat} (hm : K ≤ m) :
    Elixir.Module.Types.Descr.«equal?/2» (D m) a b =
      .ok (boolAtom (bp (GSub Nd L N d (lower a) (lower b) ∧ GSub Nd L N d (upper a) (upper b)) &&
        bp (GSub Nd L N d (lower b) (lower a) ∧ GSub Nd L N d (upper b) (upper a)))) :=
  gg_equalT pk.sp ga.toT gb.toT hm

end

theorem gg_equal_runs {Nd L : List Term} {N d K : Nat} (pk : GPkg Nd L N d K) {a b : Term} (ga : GG Nd L N d a)
    (gb : GG Nd L N d b) {m : Nat} (hm : K ≤ m) :
    ∃ s₁ s₂, Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (boolAtom s₁) ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D m) b a = .ok (boolAtom s₂) ∧
      Elixir.Module.Types.Descr.«equal?/2» (D m) a b = .ok (boolAtom (s₁ && s₂)) :=
  ⟨_, _, gg_sub pk ga gb hm, gg_sub pk gb ga hm, gg_equal pk ga gb hm⟩

/-! The gradual types of the laws with a recursive node are gradual types of its group. -/

theorem hashD_rmDyn {N : Nat} {Lf : Term → Prop} {X : List (Term × Term)} (h : HashD N Lf (.map X)) :
    HashD N Lf (.map (rmDyn X)) := by
  cases h with
  | map _ h₁ h₂ h₃ =>
    exact .map _ (fun e me => h₁ e (List.mem_filter.mp me).1) (fun e me => h₂ e (List.mem_filter.mp me).1)
      (fun e me => h₃ e (List.mem_filter.mp me).1)

theorem gg_of_gradual {Nd L : List Term} {N K : Nat} {t : Term} (ct : Canonical t) (mt : t ∈ Nd) (n : Nat)
    (pk : GPkg Nd L N (n + 1) K) {m : Nat} (hm : K ≤ m) {a : Term}
    (h : «arrows_gradual?/2» (D m) a (.tuple #[.integer n, t]) = .ok (.atom "true")) (ca : Canonical a)
    (ha : HashD N (· ∈ L) a) : GG Nd L N (n + 1) a := by
  rcases arrows_gradual_parts h with hs | ⟨X, Dy, rfl, hD, hS, hDy, hI⟩
  · exact Or.inl (arrows_static_tda ct mt n hs ca ha)
  have cDy : Canonical Dy := by
    obtain ⟨e, me, -, rfl⟩ := lookup_found _ _ _ (by rw [mapLookup_mapEntries]; exact hD)
    exact (canon_map ca e (mem_of_mem_mapEntries me)).2
  have tS := (arrows_static_tda ct mt n hS (canon_rmDyn ca) (hashD_rmDyn ha)).1
  have tD := (arrows_static_tda ct mt n hDy cDy (hashD_of_lookup ha hD)).1
  obtain ⟨c, tc, run⟩ := pk.gc.diff tS tD
  rw [run m hm] at hI
  simp only [Except.bind] at hI
  rw [g_empty1 pk tc hm] at hI
  have none : ∀ w, ¬GDen Nd L N (n + 1) c w := bp_true.mp (boolAtom_inj (by simpa using hI))
  have sem := pk.ex.1.diff tS tD hm (run m hm)
  refine Or.inr ⟨X, Dy, rfl, hD, tS, tD, fun w hw =>
    Classical.byContradiction fun hn => none w ((sem w).mpr ⟨hw, hn⟩), ha, ?_⟩
  rcases (arrows_static_tda ct mt n hDy cDy (hashD_of_lookup ha hD)).2 with rfl | ⟨B, rfl, -⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨B, rfl⟩

/-- The laws with a recursive node: for any inputs, the group of the node at one level deeper than the depth of the
laws is exact, and the gradual types of the laws among the inputs are gradual types of the group. -/
theorem group_inputs {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true) (n : Nat)
    (ins : List Term) : ∃ (Nd L : List Term) (N K : Nat), GPkg Nd L N (n + 1) K ∧ ∀ a ∈ ins, Canonical a →
      ∀ m, K ≤ m → «arrows_gradual?/2» (D m) a (.tuple #[.integer n, node]) = .ok (.atom "true") →
        GG Nd L N (n + 1) a := by
  obtain ⟨Nd, L, N, mt, hx, pk⟩ := recursive_group_pkg cn rn ins
  obtain ⟨K, p⟩ := pk (n + 1)
  exact ⟨Nd, L, N, K, p, fun a ma ca m hm h => gg_of_gradual cn mt n p hm h ca (hx a ma)⟩

/-- The depths of the laws are natural numbers, and their node is a recursive node. -/
theorem depth_rec {depth t : Term}
    (h : «depth?/1» depth = .ok (.atom "true") ∧ «recursive_node?/1» t = .ok (.atom "true")) :
    ∃ n : Nat, depth = .integer n ∧ «recursive_node?/1» t = .ok Term.true :=
  let ⟨n, e⟩ := depth_nat h.1
  ⟨n, e, h.2⟩

end Elixir.STTDescrProofsTest.Nest
