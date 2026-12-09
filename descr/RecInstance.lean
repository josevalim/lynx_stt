module

public import Erlang.program
public import RecTotal

@[expose] public section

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

theorem fieldValue_mono {v : Term} (hv : FieldValue E v) : FieldValue E' v :=
  let ⟨t, o, e, ht⟩ := hv; ⟨t, o, e, h _ ht⟩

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
