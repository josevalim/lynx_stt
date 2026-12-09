module

public import Erlang.program
public import RecGroup

@[expose] public section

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
