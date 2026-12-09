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

end Elixir.STTDescrProofsTest.Nest
