module

public import Erlang.program
public import RecArrow

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Walks over the fields of maps that decide, field by field, a property: inclusion walks whose checks on each field
decide whether the field is covered, and disjointness walks whose checks on each common field decide whether the
fields share a point. -/

/-- The inclusion walk gives a Boolean answering whether every field is covered, when each field's check decides
whether it is covered. -/
theorem iterator_sub_exact (m : Nat) (B : List (Term × Term)) (Sm : Term) (P : Term × Term → Prop) :
    ∀ es : List (Term × Term),
      (∀ e ∈ es, ∀ y, mapLookup B e.1 = some y → ∃ r,
        Elixir.Module.Types.Descr.«bare_difference/3» (D m) e.1 e.2 y = .ok r ∧
        (kept (e.1, r) = Bool.false → P e) ∧
        (kept (e.1, r) = Bool.true → ∃ b : Bool,
          Elixir.Module.Types.Descr.«empty_key?/3» (D m) e.1 r Sm = .ok (boolAtom b) ∧ (b = Bool.true ↔ P e))) →
      (∀ e ∈ es, mapLookup B e.1 = Option.none → ∃ b : Bool,
        Elixir.Module.Types.Descr.«empty_key?/3» (D m) e.1 e.2 Sm = .ok (boolAtom b) ∧ (b = Bool.true ↔ P e)) →
      ∃ b : Bool, (do
        let it ← Erlang.maps.«next/1» (Term.list (es.map fun (e : Term × Term) => .tuple #[e.1, e.2]))
        Elixir.Module.Types.Descr.«iterator_empty_difference_subtype?/3» (D m) it (.map B) Sm) = .ok (boolAtom b) ∧
        (b = Bool.true ↔ ∀ e ∈ es, P e) := by
  intro es
  induction es with
  | nil =>
    intro _ _
    refine ⟨Bool.true, ?_, by simp⟩
    simp [Term.list, Erlang.maps.«next/1»]
    unfold Elixir.Module.Types.Descr.«iterator_empty_difference_subtype?/3»
    rfl
  | cons e rest ih =>
    intro both alone
    obtain ⟨bt, ht, st⟩ := ih (fun e' m => both e' (List.mem_cons_of_mem _ m))
      (fun e' m => alone e' (List.mem_cons_of_mem _ m))
    obtain ⟨b₁, h₁, s₁⟩ : ∃ b₁ : Bool, ((do
        let it ← Erlang.maps.«next/1» (Term.list ((e :: rest).map fun (e : Term × Term) => .tuple #[e.1, e.2]))
        Elixir.Module.Types.Descr.«iterator_empty_difference_subtype?/3» (D m) it (.map B) Sm) =
          Lynx.Except.andAlso (.ok (boolAtom b₁)) (do
            let it ← Erlang.maps.«next/1» (Term.list (rest.map fun (e : Term × Term) => .tuple #[e.1, e.2]))
            Elixir.Module.Types.Descr.«iterator_empty_difference_subtype?/3» (D m) it (.map B) Sm) true) ∧
          (b₁ = Bool.true ↔ P e) := by
      cases hb : mapLookup B e.1 with
      | none =>
        obtain ⟨b₁, e₁, s₁⟩ := alone e List.mem_cons_self hb
        refine ⟨b₁, ?_, s₁⟩
        simp only [List.map, Term.list, next_cons, Lynx.Except.ok_bind]
        rw [Elixir.Module.Types.Descr.«iterator_empty_difference_subtype?/3».eq_def]
        simp [getMapKeys_single, hb, e₁]
      | some y =>
        obtain ⟨r, rr, kf, kk⟩ := both e List.mem_cons_self y hb
        by_cases k : kept (e.1, r) = Bool.true
        · obtain ⟨eb, e₁, seb⟩ := kk k
          have ⟨z, b0⟩ : compareExact (fuel r (.integer 0)) r (.integer 0) ≠ .eq ∧
              compareExact (fuel r (.atom "bdd_bot")) r (.atom "bdd_bot") ≠ .eq := by
            simpa [kept] using k
          refine ⟨eb, ?_, seb⟩
          simp only [List.map, Term.list, next_cons, Lynx.Except.ok_bind]
          rw [Elixir.Module.Types.Descr.«iterator_empty_difference_subtype?/3».eq_def]
          simp [getMapKeys_single, hb, rr, z, b0, e₁, Lynx.Except.orElse]
        · refine ⟨Bool.true, ?_, by simpa using kf (by simpa using k)⟩
          simp only [List.map, Term.list, next_cons, Lynx.Except.ok_bind]
          rw [Elixir.Module.Types.Descr.«iterator_empty_difference_subtype?/3».eq_def]
          rcases dropped (by simpa using k) with h | h <;> rw [h] at rr <;>
            simp [getMapKeys_single, hb, rr, Lynx.Except.orElse]
    refine ⟨b₁ && bt, ?_, ?_⟩
    · rw [h₁, ht, andAlso_bool]
    · simp only [Bool.and_eq_true, s₁, st, List.forall_mem_cons]

/-- The disjointness walk over common fields answers false exactly when the checks on each common field find it
disjoint, when these checks decide a property of the fields. -/
theorem walk_disj_exact (K' : Nat) (B : List (Term × Term)) (Sm : Term) (Q : Term → Term → Term → Prop)
    (es : List (Term × Term)) (keys : ∀ e ∈ es, ∃ s : String, e.1 = .atom s)
    (tot : ∀ e ∈ es, ∀ y, mapLookup B e.1 = some y → DisjTot K' Sm e.1 e.2 y)
    (out : ∀ e ∈ es, ∀ y, mapLookup B e.1 = some y → DisjOut K' Sm e.1 e.2 y → Q e.1 e.2 y)
    (all : ∀ e ∈ es, ∀ y, mapLookup B e.1 = some y → Q e.1 e.2 y → ∀ d', K' ≤ d' → DisjAll d' Sm e.1 e.2 y)
    {m : Nat} (hm : K' + es.length ≤ m) {b : Bool}
    (run : (do
        let it ← Erlang.maps.«next/1» (Term.list (es.map fun (e : Term × Term) => .tuple #[e.1, e.2]))
        Elixir.Module.Types.Descr.«iterator_non_disjoint_intersection?/3» (D m) it (.map B) Sm) = .ok (boolAtom b)) :
    b = Bool.false ↔ ∀ e ∈ es, ∀ y, mapLookup B e.1 = some y → Q e.1 e.2 y := by
  constructor
  · intro hb
    subst hb
    exact fun e me y hy => out e me y hy (iter_disj_gen K' B Sm es keys tot m hm run e me y hy)
  · intro h
    have f := iter_disj_false_seen K' B Sm es keys (fun e me y hy => all e me y hy (h e me y hy)) m hm
    rw [run] at f
    cases b <;> simp_all [boolAtom]

/-- `disjoint_seen?/3` of static maps walks the map with fewer fields over the other. -/
theorem disj_seen_walk_le (d : Dispatcher) {A B : List (Term × Term)} (Sm : Term)
    (sA : mapLookup A (.atom "dynamic") = Option.none) (sB : mapLookup B (.atom "dynamic") = Option.none)
    {sa sb : Int} (hsa : Erlang.erlang.«map_size/1» (.map A) = .ok (.integer sa))
    (hsb : Erlang.erlang.«map_size/1» (.map B) = .ok (.integer sb)) (le : ¬sa > sb) :
    Elixir.Module.Types.Descr.«disjoint_seen?/3» d (.map A) (.map B) Sm = (do
      let it ← Erlang.maps.«next/1» (Term.list ((mapEntries A).map fun (e : Term × Term) => .tuple #[e.1, e.2]))
      Elixir.Module.Types.Descr.«iterator_non_disjoint_intersection?/3» d it (.map B) Sm).bind
        fun r => Erlang.erlang.«not/1» r := by
  rw [disj_seen_maps _ _ _ _ sA sB, Elixir.Module.Types.Descr.«non_disjoint_intersection?/3».eq_def]
  simp [hsa, hsb, le, Erlang.maps.«iterator/1»]

theorem disj_seen_walk_gt (d : Dispatcher) {A B : List (Term × Term)} (Sm : Term)
    (sA : mapLookup A (.atom "dynamic") = Option.none) (sB : mapLookup B (.atom "dynamic") = Option.none)
    {sa sb : Int} (hsa : Erlang.erlang.«map_size/1» (.map A) = .ok (.integer sa))
    (hsb : Erlang.erlang.«map_size/1» (.map B) = .ok (.integer sb)) (gt : sa > sb) :
    Elixir.Module.Types.Descr.«disjoint_seen?/3» d (.map A) (.map B) Sm = (do
      let it ← Erlang.maps.«next/1» (Term.list ((mapEntries B).map fun (e : Term × Term) => .tuple #[e.1, e.2]))
      Elixir.Module.Types.Descr.«iterator_non_disjoint_intersection?/3» d it (.map A) Sm).bind
        fun r => Erlang.erlang.«not/1» r := by
  rw [disj_seen_maps _ _ _ _ sA sB, Elixir.Module.Types.Descr.«non_disjoint_intersection?/3».eq_def]
  simp [hsa, hsb, gt, Erlang.maps.«iterator/1»]

theorem not_bool_run {c : Except Exception Term} {s : Bool}
    (h : (do let w ← c; Erlang.erlang.«not/1» w) = .ok (boolAtom s)) : c = .ok (boolAtom !s) := by
  cases c with
  | error e => simp at h
  | ok w =>
    change Erlang.erlang.«not/1» w = _ at h
    unfold Erlang.erlang.«not/1» at h
    cases s <;> split at h <;> simp_all [boolAtom, Term.true, Term.false]

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Types with arrows between pure types: the pure types of a depth `j`, and maps, under the deep invariant, whose
structural fields hold pure types of depth `j` and whose function field holds arrows between them. They are types with
arrows of depth `j + 1`; for `j = 0` they are the types with arrows of depth 1. -/

/-- The pure types of depth `j` and the maps over them whose function fields are arrows between them. -/
def TDQ (Nd L : List Term) (N j : Nat) (x : Term) : Prop :=
  TDH Nd L N j x ∨ (MapC (FunA (TDH Nd L N j)) (TDH Nd L N j) x ∧ HashD N (· ∈ L) x)

section
variable {Nd L : List Term} {N j : Nat}

theorem tdq_hashD {x : Term} (h : TDQ Nd L N j x) : HashD N (· ∈ L) x := h.elim (·.2) (·.2)

theorem tdq_tda {x : Term} (h : TDQ Nd L N j x) : TDA Nd L N (j + 1) x := by
  rcases h with h | ⟨⟨M, rfl, sM⟩, hM⟩
  · exact Or.inl (tdh_tda h)
  · exact Or.inr ⟨⟨M, rfl, (sM.mono_el fun _ h => tdh_tda h).mono_fun fun f => FunA.mono (fun _ h => tdh_tda h) f⟩,
      hM⟩

/-- The types with arrows of depth 1 are the types with arrows between the group's own element types. -/
theorem tda1_tdq {x : Term} : TDA Nd L N 1 x ↔ TDQ Nd L N 0 x := Iff.rfl

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Fields of the maps with arrows between pure types of depth `j`: fields over these pure types whose function field
holds arrows between them. Each field, as a map with that field only, is such a type, a pure one of depth `j + 1` when it
is not the function field. -/

/-- Fields over the pure types of depth `j` with arrows between them. -/
abbrev FieldAj (Nd L : List Term) (N j : Nat) (name : String) (x : Term) : Prop :=
  FieldC (FunA (TDH Nd L N j)) (TField (TDH Nd L N j)) (LF (TDH Nd L N j)) (MField (TDH Nd L N j)) name x

theorem fieldC_names {Fn TF LF MF : Term → Prop} {name : String} {x : Term} (h : FieldC Fn TF LF MF name x) :
    name ∈ names := by
  rcases fieldC_cases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [names]

theorem fieldC_funTop_of {Fn TF LF MF : Term → Prop} {name : String} {x : Term} (h : FieldC Fn TF LF MF name x)
    (nf : name ≠ "fun") : FieldC FunTop TF LF MF name x := by
  rcases h with h | h | ⟨rfl, -⟩ | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact absurd rfl nf
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

theorem lookup_single_self (name : String) (x : Term) : mapLookup [(.atom name, x)] (.atom name) = some x := by
  simp [mapLookup]

/-- A map with a single field. -/
theorem single_descrC {Fn TF LF MF : Term → Prop} {name : String} {x : Term} (fx : FieldC Fn TF LF MF name x) :
    DescrC Fn TF LF MF [(.atom name, x)] := by
  refine ⟨fun q h => ?_, fun name' w h => ?_⟩
  · simp only [mapLookup, List.find?] at h
    split at h
    · rename_i e
      exact ⟨name, fieldC_names fx, ((compareExact_eq_atom _ _).mp (by simpa [equalExact_eq_decide] using e))⟩
    · simp at h
  · simp only [mapLookup, List.find?] at h
    split at h
    · rename_i e
      have en : name' = name := by simpa [equalExact_eq_decide] using e
      subst en
      simp at h; subst h; exact fx
    · simp at h

theorem single_hashD {N : Nat} {L : List Term} {name : String} {x : Term} (hx : HashD N (· ∈ L) x) :
    HashD N (· ∈ L) (.map [(.atom name, x)]) :=
  hashD_map.mpr fun e me => by
    simp only [List.mem_singleton] at me; subst me
    exact ⟨.atom _, hx, keyB_atom⟩

section
variable {Nd L : List Term} {N j : Nat}

theorem single_tdq {name : String} {x : Term} (fx : FieldAj Nd L N j name x) (hx : HashD N (· ∈ L) x) :
    TDQ Nd L N j (.map [(.atom name, x)]) :=
  Or.inr ⟨⟨_, rfl, single_descrC fx⟩, single_hashD hx⟩

theorem single_tdh {name : String} {x : Term} (fx : FieldAj Nd L N j name x) (nf : name ≠ "fun")
    (hx : HashD N (· ∈ L) x) : TDH Nd L N (j + 1) (.map [(.atom name, x)]) :=
  ⟨Or.inr ⟨_, rfl, (single_descrC (fieldC_funTop_of fx nf)).mono_el (E' := TD FunTop Nd L N j) fun _ h => h.1⟩,
    single_hashD hx⟩

/-- These fields are fields of the types with arrows of any depth from `j`. -/
theorem fieldAj_up {d' : Nat} (le : j ≤ d') {name : String} {x : Term} (fx : FieldAj Nd L N j name x) :
    FieldC (FunA (TDA Nd L N d')) (TField (TDA Nd L N d')) (LF (TDA Nd L N d')) (MField (TDA Nd L N d')) name x := by
  have toA : ∀ {y}, TDH Nd L N j y → TDA Nd L N d' y := fun h => tda_mono le (tdh_tda h)
  exact (((single_descrC fx).mono_el (E' := TDA Nd L N d') fun _ h => toA h).mono_fun
    fun f => FunA.mono (fun _ h => toA h) f).fields name x (lookup_single_self name x)

/-- The maps with arrows between pure types of depth `j` are maps over their fields. -/
theorem tdq_map {A : List (Term × Term)} {K' : Nat} {exp : Term → Term}
    (gc0 : GClass FunTop Nd (TDH Nd L N j) exp K') (h : TDQ Nd L N j (.map A)) :
    DescrC (FunA (TDH Nd L N j)) (TField (TDH Nd L N j)) (LF (TDH Nd L N j)) (MField (TDH Nd L N j)) A ∧
      HashD N (· ∈ L) (.map A) := by
  refine ⟨?_, tdq_hashD h⟩
  rcases h with h | ⟨⟨M, ee, sM⟩, -⟩
  · rcases gc0.cases h with ee | mn | ⟨M, ee, sM⟩
    · cases ee
    · exact absurd mn (map_notin gc0 A)
    · cases ee; exact sM.mono_fun fun f => funTop_funA f
  · cases ee; exact sM

end

section
variable {Nd L : List Term} {N K j : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp)
include g no

/-- The fields with arrows between pure types decide their emptiness, as maps with that field only, under seen sets
whose pure keys hold no values and that hold no BDD keyed by an arity. -/
theorem field_exactQ (dc : DomClosed N L) {d₁ d' : Nat} (h₁ : j + 1 ≤ d₁) (le : d₁ ≤ d') : ∃ K',
    ∀ {S : List (Term × Term)}, AllEmpty Nd (TDH Nd L N d₁) exp S → NoArity S → ∀ {name : String} {x : Term},
    FieldAj Nd L N j name x → HashD N (· ∈ L) x →
    ∃ b : Bool, (∀ m, K' ≤ m →
        Elixir.Module.Types.Descr.«empty_key?/3» (D m) (.atom name) x (.map S) = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ ∀ w, ¬gdw (TDA Nd L N d') Nd exp (.map [(.atom name, x)]) w) := by
  obtain ⟨KA, gcA, -⟩ := gclassA g no d'
  obtain ⟨KE, ex⟩ := pure_exact g no le
  obtain ⟨KF, fex⟩ := pure_fun_exact g no (d := j) h₁ le
  obtain ⟨K0, gcd0, -⟩ := gclass_depth g no j
  have gc0 := gclassH g no gcd0
  have hKA := gcA.hK
  refine ⟨KA + KE + KF + 4, fun {S} hS hN {name x} fx hx => ?_⟩
  have toA0 : ∀ {y}, TDH Nd L N j y → TDA Nd L N d' y := fun h => tda_mono (by omega) (tdh_tda h)
  by_cases nf : name = "fun"
  · subst nf
    obtain ⟨p, R, ef, -, bR, kR⟩ := fieldC_fun fx
    subst ef
    have hR : HashD N (· ∈ L) (.map R) := by
      have := (hashD_tuple (l := [.atom (if p then "union" else "negation"), .map R])).mp hx
      exact this.1 _ (by simp)
    obtain ⟨b, rb, sb⟩ := fex hS hN (fieldC_fun fx) (fun k b hb n hn =>
      funLitA_of dc (fun ha => tdh_static gc0 ha) (bR k b hb) (hashD_mapLookup (hashD_map.mp hR) hb) hn)
    refine ⟨b, fun m hm => by simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using rb m (by omega), ?_⟩
    rw [sb, ← fun_field_empty gcA (C := TDH Nd L N j) (fun h => toA0 h)
      (show FunA (TDH Nd L N j) _ from fieldC_fun fx)]
    exact forall_congr' fun w => not_congr (single_gdw gcA w).symm
  have hs : TDH Nd L N d₁ (.map [(.atom name, x)]) := tdh_le h₁ (single_tdh fx nf hx)
  rcases fieldC_cases fx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨Bool.false, fun m _ => by rw [Elixir.Module.Types.Descr.«empty_key?/3».eq_def]; rfl,
      (ex hS).1.empty hs rfl (Nat.le_refl _) (single_basic_run (m := KE) (S := .map S) (x := x) (Or.inr rfl))⟩
  · exact ⟨Bool.false, fun m _ => by rw [Elixir.Module.Types.Descr.«empty_key?/3».eq_def]; rfl,
      (ex hS).1.empty hs rfl (Nat.le_refl _) (single_basic_run (m := KE) (S := .map S) (x := x) (Or.inl rfl))⟩
  · exact absurd rfl nf
  all_goals
    obtain ⟨bk, rk⟩ := field_kind_run gcA (fieldAj_up (by omega) fx) (by simp) S
    exact ⟨bk, fun m hm => rk m (by omega),
      (ex hS).1.empty hs rfl (by omega) (single_kind_run (by simp) (rk (KA + KE + 4) (by omega)))⟩

/-- The types with arrows between pure types unfold to such maps holding the same values. -/
theorem unfQ {d' : Nat} (le : j ≤ d') {a : Term} (ha : TDQ Nd L N j a) :
    ∃ A, (∀ m, 3 ≤ m → Unf (D m) a A) ∧
      DescrC (FunA (TDH Nd L N j)) (TField (TDH Nd L N j)) (LF (TDH Nd L N j)) (MField (TDH Nd L N j)) A ∧
      HashD N (· ∈ L) (.map A) ∧ (∀ w, gdw (TDA Nd L N d') Nd exp a w ↔ gdw (TDA Nd L N d') Nd exp (.map A) w) := by
  obtain ⟨KA, gcA, -⟩ := gclassA g no d'
  obtain ⟨K0, gcd0, -⟩ := gclass_depth g no j
  have gc0 := gclassH g no gcd0
  by_cases ta : a = .atom "term"
  · subst ta
    obtain ⟨T, term, -⟩ := unfolded_term_fields
    obtain ⟨-, sT⟩ := gdw_unfolded_term gc0 term ⟨GVal.atm .nil, wf_atm _⟩
    exact ⟨T, fun m _ => Or.inl ⟨rfl, term⟩, sT.mono_fun fun f => funTop_funA f, g.term T term, fun w =>
      ⟨fun _ => (gdw_unfolded_term gcA term w).1, fun _ => (tyBase gcA).den_term w⟩⟩
  rcases ha with ha | ⟨⟨M, rfl, sM⟩, hM⟩
  · obtain ⟨A, uA, sA, -⟩ := eld_unf gc0 ha ta
    obtain ⟨A', uA', hA', -⟩ := (tdh_hu g no gcd0 ha).2 ta
    obtain rfl := unf_det (uA 3 (Nat.le_refl _)) (uA' 3 (Nat.le_refl _))
    obtain ⟨A'', uA'', -, eA⟩ := eld_unf gcA (tda_mono le (tdh_tda ha)) ta
    obtain rfl := unf_det (uA 3 (Nat.le_refl _)) (uA'' 3 (Nat.le_refl _))
    exact ⟨A, uA, sA.mono_fun fun f => funTop_funA f, hA', eA⟩
  · exact ⟨M, fun m _ => Or.inr (Or.inl rfl), sM, hM, fun w => Iff.rfl⟩

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

section
variable {Nd L : List Term} {N K j : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp)
include g no

/-- The types with arrows between pure types of a depth intersect into such types. -/
theorem tdq_inter : ∃ K', ∀ {a b : Term}, TDQ Nd L N j a → TDQ Nd L N j b → ∃ c, TDQ Nd L N j c ∧
    ∀ m, K' ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c := by
  obtain ⟨KB, gcB, -⟩ := gclassA g no (j + 1)
  obtain ⟨Kj, gcdj, -⟩ := gclass_depth g no j
  have gcj := gclassH g no gcdj
  refine ⟨KB + 3, fun {a b} ha hb => ?_⟩
  obtain ⟨c, hc, run⟩ := gcB.inter (tdq_tda ha) (tdq_tda hb)
  have unf : ∀ {x}, TDQ Nd L N j x → x ≠ .atom "term" → UnfC (FunA (TDH Nd L N j)) (TDH Nd L N j) x :=
    fun hx _ => let ⟨A, uA, sA, _, _⟩ := unfQ g no (d' := j) (Nat.le_refl _) hx; ⟨A, uA, sA⟩
  refine ⟨c, ?_, fun m hm => run m (by omega)⟩
  rcases closed_inter (K := KB + 3) (E := TDH Nd L N j) (Fn := FunA (TDH Nd L N j)) gcj.ops.term
    (fun h => (tyBase gcj).shape h) (funOps 0) (by omega) (unf ha) (unf hb) (fun m hm => run m (by omega))
    with rfl | rfl | mc
  · exact ha
  · exact hb
  · exact Or.inr ⟨mc, tda_hashD hc⟩

/-- The types with arrows between pure types of depth `j` decide their emptiness exactly, under seen sets whose pure
keys hold no values and that hold no BDD keyed by an arity, when the arrows of the deep invariant have domains under
it. -/
theorem arrow_emptyQ (dc : DomClosed N L) {d₁ d' : Nat} (h₁ : j + 1 ≤ d₁) (le : d₁ ≤ d') : ∃ K',
    ∀ {S : List (Term × Term)}, AllEmpty Nd (TDH Nd L N d₁) exp S → NoArity S → ∀ {a : Term}, TDQ Nd L N j a →
    ∃ b : Bool, (∀ m, K' ≤ m → Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map S) = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ ∀ w, ¬gdw (TDA Nd L N d') Nd exp a w) := by
  obtain ⟨KA, gcA, -⟩ := gclassA g no d'
  obtain ⟨KE, ex⟩ := pure_exact g no le
  obtain ⟨KD, gcdD, -⟩ := gclass_depth g no d₁
  have gcD := gclassH g no gcdD
  obtain ⟨KF, fe⟩ := field_exactQ g no dc h₁ le
  refine ⟨KE + KD + KF, fun {S} hS hN {a} ha => ?_⟩
  rcases ha with ha | ⟨⟨M, rfl, sM⟩, hM⟩
  · have hD : TDH Nd L N d₁ a := tdh_le (by omega) ha
    obtain ⟨b, rb⟩ := gcD.ops.empty hD S
    exact ⟨b, fun m hm => rb m (by omega), (ex hS).1.empty hD rfl (by omega) (rb (KE + KD) (by omega))⟩
  by_cases ne : M = []
  · subst ne
    exact ⟨Bool.true, fun m _ => by rw [empty_none_seen]; rfl, ⟨fun _ w => gdw_none gcA w, fun _ => rfl⟩⟩
  have keys : ∀ name x, mapLookup M (.atom name) = some x → name ∈ names :=
    fun name x hx => fieldC_names (sM.fields name x hx)
  let FE : String → Term → Prop := fun name x => ∀ w, ¬gdw (TDA Nd L N d') Nd exp (.map [(.atom name, x)]) w
  have per : ∀ m, KE + KD + KF ≤ m → ∃ bM,
      Elixir.Module.Types.Descr.«empty_seen?/2» (D m) (.map M) (.map S) = .ok (boolAtom bM) ∧
        (bM = Bool.true ↔ ∀ name x, mapLookup M (.atom name) = some x → FE name x) := fun m hm =>
    descr_empty_fields sM.static ne keys FE (fun name x => bp (FE name x))
      (fun name x hx _ => by
        obtain ⟨b, rb, sb⟩ := fe hS hN (sM.fields name x hx) (hashD_mapLookup (hashD_map.mp hM) hx)
        rw [← bool_bp sb]; exact rb m (by omega))
      (fun name x hx hn h => by
        obtain ⟨b, rb, sb⟩ := fe hS hN (sM.fields name x hx) (hashD_mapLookup (hashD_map.mp hM) hx)
        have e : Elixir.Module.Types.Descr.«empty_key?/3» (D m) (.atom name) x (.map S) = .ok (boolAtom Bool.false) := by
          rcases hn with rfl | rfl <;> (rw [Elixir.Module.Types.Descr.«empty_key?/3».eq_def]; rfl)
        have e' := (rb m (by omega)).symm.trans e
        have := sb.mpr h
        subst this
        simp [boolAtom] at e')
      (fun name x _ => bp_true)
  refine ⟨bp (∀ name x, mapLookup M (.atom name) = some x → FE name x), fun m hm => ?_, ?_⟩
  · obtain ⟨bM, r, s⟩ := per m hm
    rw [r, bool_bp s]
  · rw [bp_true, map_empty_fields gcA]

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Inclusion and disjointness of maps, field by field. -/

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {exp : Term → Term} {K : Nat}
  (gc : GClass Fn Nd Ty exp K)
include gc

/-- A map is included in another exactly when each of its fields, as a map with that field only, is. -/
theorem entries_sub_iff {A B : List (Term × Term)}
    (keys : ∀ q, (mapLookup A q).isSome → ∃ name ∈ names, q = .atom name) :
    (∀ e ∈ mapEntries A, ∀ w, gdw Ty Nd exp (.map [e]) w → gdw Ty Nd exp (.map B) w) ↔
      ∀ w, gdw Ty Nd exp (.map A) w → gdw Ty Nd exp (.map B) w := by
  constructor
  · intro h w hw
    rw [gdw_map_iff gc] at hw
    cases hx : mapLookup A (.atom (gptW Ty Nd exp w).1.1) with
    | none => rw [hx, dn_none] at hw; cases hw
    | some x =>
      obtain ⟨e, me, qe, ex⟩ := lookup_entry hx
      have e1 : e.1 = .atom (gptW Ty Nd exp w).1.1 := by simpa using Lynx.Term.compareExact_eq_symm qe
      apply h e me w
      obtain ⟨k, v⟩ := e
      simp only at e1 ex
      subst e1 ex
      rw [single_gdw gc]
      rw [hx] at hw
      exact ⟨rfl, hw⟩
  · intro h e me w hw
    obtain ⟨k, v⟩ := e
    have hx : mapLookup A k = some v := mapLookup_of_mem_mapEntries me
    obtain ⟨name, -, rfl⟩ := keys k (by simp [hx])
    obtain ⟨hn, hd⟩ := (single_gdw gc w).mp hw
    apply h w
    rw [gdw_map_iff gc, hn, hx]
    exact hd

/-- Two maps are disjoint exactly when each common field, as maps with that field only, is. -/
theorem entries_disj_iff {X Y : List (Term × Term)}
    (keys : ∀ q, (mapLookup X q).isSome → ∃ name ∈ names, q = .atom name) :
    (∀ e ∈ mapEntries X, ∀ y, mapLookup Y e.1 = some y →
      ∀ w, gdw Ty Nd exp (.map [(e.1, e.2)]) w → gdw Ty Nd exp (.map [(e.1, y)]) w → False) ↔
      ∀ w, gdw Ty Nd exp (.map X) w → gdw Ty Nd exp (.map Y) w → False := by
  constructor
  · intro h w hX hY
    rw [gdw_map_iff gc] at hX hY
    cases hx : mapLookup X (.atom (gptW Ty Nd exp w).1.1) with
    | none => rw [hx, dn_none] at hX; cases hX
    | some x =>
    cases hy : mapLookup Y (.atom (gptW Ty Nd exp w).1.1) with
    | none => rw [hy, dn_none] at hY; cases hY
    | some y =>
      obtain ⟨e, me, qe, ex⟩ := lookup_entry hx
      have e1 : e.1 = .atom (gptW Ty Nd exp w).1.1 := by simpa using Lynx.Term.compareExact_eq_symm qe
      obtain ⟨k, v⟩ := e
      simp only at e1 ex
      subst e1 ex
      rw [hx] at hX
      rw [hy] at hY
      exact h _ me y hy w ((single_gdw gc w).mpr ⟨rfl, hX⟩) ((single_gdw gc w).mpr ⟨rfl, hY⟩)
  · intro h e me y hy w hx hy'
    obtain ⟨k, v⟩ := e
    have hxv : mapLookup X k = some v := mapLookup_of_mem_mapEntries me
    obtain ⟨name, -, rfl⟩ := keys k (by simp [hxv])
    obtain ⟨hn, hd⟩ := (single_gdw gc w).mp hx
    obtain ⟨-, hd'⟩ := (single_gdw gc w).mp hy'
    exact h w (by rw [gdw_map_iff gc, hn, hxv]; exact hd) (by rw [gdw_map_iff gc, hn, hy]; exact hd')

end

section
variable {Nd L : List Term} {N K j : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp)
include g no

/-- `empty_difference_subtype?/3` decides inclusion of the types with arrows between pure types, under seen sets whose
pure keys hold no values and that hold no BDD keyed by an arity, when the arrows of the deep invariant have domains
under it. -/
theorem arrow_subQ (dc : DomClosed N L) {d₁ d' : Nat} (h₁ : j + 1 ≤ d₁) (le : d₁ ≤ d') : ∃ K',
    ∀ {S : List (Term × Term)}, AllEmpty Nd (TDH Nd L N d₁) exp S → NoArity S →
    ∀ {a b : Term} {m : Nat} {s : Bool}, TDQ Nd L N j a → TDQ Nd L N j b → K' ≤ m →
    Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D m) a b (.map S) = .ok (boolAtom s) →
    (s = Bool.true ↔ ∀ w, gdw (TDA Nd L N d') Nd exp a w → gdw (TDA Nd L N d') Nd exp b w) := by
  obtain ⟨KA, gcA, -⟩ := gclassA g no d'
  obtain ⟨K0, gcd0, -⟩ := gclass_depth g no j
  have gc0 := gclassH g no gcd0
  obtain ⟨KF, fe⟩ := field_exactQ g no dc h₁ le
  refine ⟨KF + 3, fun {S} hS hN {a b m s} ha hb hm run => ?_⟩
  by_cases tb : b = .atom "term"
  · subst tb
    have r : Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D m) a (.atom "term") (.map S) =
        .ok (.atom "true") := by
      rcases gcA.cases (tda_mono (by omega) (tdq_tda ha)) with rfl | mn | ⟨A, rfl, sA⟩
      · exact edsub_term_right _ _ (Or.inl rfl)
      · obtain ⟨k, x, S', e⟩ := gcA.shape a mn; rw [e]; exact edsub_node_term _ _
      · exact edsub_term_right _ _ (Or.inr ⟨A, rfl, sA.static⟩)
    rw [r] at run
    have : s = Bool.true := by cases s <;> simp_all [boolAtom]
    subst this
    exact ⟨fun _ w _ => (tyBase gcA).den_term w, fun _ => rfl⟩
  obtain ⟨A, uA, sA, hA, eA⟩ := unfQ g no (d' := d') (by omega) ha
  obtain ⟨B, uB, sB, hB, eB⟩ := unfQ g no (d' := d') (by omega) hb
  rw [unf_edsub _ (uA m (by omega)) (uB m (by omega)) tb sA.static sB.static, edsub_walk _ A B _ sA.static] at run
  obtain ⟨b', rb, sb⟩ := iterator_sub_exact m B (.map S)
    (fun e => ∀ w, gdw (TDA Nd L N d') Nd exp (.map [e]) w → gdw (TDA Nd L N d') Nd exp (.map B) w) (mapEntries A)
    (fun e me y hy => by
      obtain ⟨k, x⟩ := e
      have hx : mapLookup A k = some x := mapLookup_of_mem_mapEntries me
      obtain ⟨name, -, rfl⟩ := sA.keys k (by simp [hx])
      simp only at hy ⊢
      have fx := sA.fields name x hx
      have fy := sB.fields name y hy
      have hxH := hashD_mapLookup (hashD_map.mp hA) hx
      have hyH := hashD_mapLookup (hashD_map.mp hB) hy
      obtain ⟨r, run0, k0, -⟩ := fieldC_diff (FV := fun _ _ => True)
        (shapeOps gc0.ops.term (fun h => (tyBase gc0).shape h) 1) (funOps 0) (m := m) (by omega) fx fy
      obtain ⟨r', run1, -, sem⟩ := fieldC_diff (FV := FVal (TDA Nd L N d') (gdw (TDA Nd L N d') Nd exp))
        (groupOps gcA 1) gcA.fn.ops (m := m) (by omega) (fieldAj_up (by omega) fx) (fieldAj_up (by omega) fy)
      rw [run0] at run1; cases run1
      have semW : ∀ w, (gptW (TDA Nd L N d') Nd exp w).1.1 = name →
          dn name (keptO name r) (gptW (TDA Nd L N d') Nd exp w).1.2 =
            (dn name (some x) (gptW (TDA Nd L N d') Nd exp w).1.2 &&
              !dn name (some y) (gptW (TDA Nd L N d') Nd exp w).1.2) :=
        fun w hn => sem _ (by rw [← hn]; exact (gptW _ _ _ w).2.2)
      have inB : ∀ w, (gptW (TDA Nd L N d') Nd exp w).1.1 = name →
          (gdw (TDA Nd L N d') Nd exp (.map B) w ↔ dn name (some y) (gptW (TDA Nd L N d') Nd exp w).1.2 = Bool.true) :=
        fun w hn => by rw [gdw_map_iff gcA, hn, hy]
      refine ⟨r, run0, fun kf w hw => ?_, fun kt => ?_⟩
      · obtain ⟨hn, hd⟩ := (single_gdw gcA w).mp hw
        have hs := semW w hn
        rw [keptO_false kf, dn_none, hd] at hs
        rw [inB w hn]
        cases h : dn name (some y) (gptW (TDA Nd L N d') Nd exp w).1.2
        · rw [h] at hs; simp at hs
        · rfl
      · have fr := (k0 kt).1
        have hr : HashD N (· ∈ L) r := (kind3_hashD g.hN (fun v h => g.leaf v h) m).2.2 _ _ _ _ run0 (.atom _) hxH hyH
        obtain ⟨bb, rbb, sbb⟩ := fe hS hN fr hr
        refine ⟨bb, rbb m (by omega), sbb.trans ⟨fun h w hw => ?_, fun h w hw => ?_⟩⟩
        · obtain ⟨hn, hd⟩ := (single_gdw gcA w).mp hw
          rw [inB w hn]
          cases hyv : dn name (some y) (gptW (TDA Nd L N d') Nd exp w).1.2
          · exfalso
            apply h w
            rw [single_gdw gcA]
            refine ⟨hn, ?_⟩
            have hs := semW w hn
            rw [keptO_true kt] at hs
            rw [hs, hd, hyv]
            rfl
          · rfl
        · obtain ⟨hn, hd⟩ := (single_gdw gcA w).mp hw
          have hs := semW w hn
          rw [keptO_true kt, hd] at hs
          have dx : dn name (some x) (gptW (TDA Nd L N d') Nd exp w).1.2 = Bool.true := by
            cases h₁ : dn name (some x) (gptW (TDA Nd L N d') Nd exp w).1.2
            · rw [h₁] at hs; simp at hs
            · rfl
          have dy : dn name (some y) (gptW (TDA Nd L N d') Nd exp w).1.2 = Bool.false := by
            cases h₁ : dn name (some y) (gptW (TDA Nd L N d') Nd exp w).1.2
            · rfl
            · rw [h₁] at hs; simp at hs
          have := (inB w hn).mp (h w ((single_gdw gcA w).mpr ⟨hn, dx⟩))
          rw [dy] at this
          cases this)
    (fun e me hnone => by
      obtain ⟨k, x⟩ := e
      have hx : mapLookup A k = some x := mapLookup_of_mem_mapEntries me
      obtain ⟨name, -, rfl⟩ := sA.keys k (by simp [hx])
      simp only at hnone ⊢
      obtain ⟨bb, rbb, sbb⟩ := fe hS hN (sA.fields name x hx) (hashD_mapLookup (hashD_map.mp hA) hx)
      refine ⟨bb, rbb m (by omega), sbb.trans ⟨fun h w hw => absurd hw (h w), fun h w hw => ?_⟩⟩
      have := h w hw
      obtain ⟨hn, -⟩ := (single_gdw gcA w).mp hw
      rw [gdw_map_iff gcA, hn, hnone, dn_none] at this
      cases this)
  rw [rb] at run
  have es : s = b' := by
    cases s <;> cases b' <;> simp_all [boolAtom]
  subst es
  rw [sb, entries_sub_iff gcA sA.keys]
  exact ⟨fun h w hw => (eB w).mpr (h w ((eA w).mp hw)), fun h w hw => (eB w).mp (h w ((eA w).mpr hw))⟩

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

theorem map_size_single (k v : Term) : Erlang.erlang.«map_size/1» (.map [(k, v)]) = .ok (.integer 1) := by
  simp [Erlang.erlang.«map_size/1», List.eraseDupsBy, List.eraseDupsBy.loop]

theorem lazyKey_iff {name : String} : LazyKey (.atom name) ↔ name = "map" ∨ name = "tuple" ∨ name = "list" := by
  simp [LazyKey]

section
variable {Nd L : List Term} {N K j : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp)
include g no

/-- The intersection of two fields with arrows between pure types is dropped or decides its emptiness exactly as
whether the fields, as maps with that field only, are disjoint. -/
theorem field_inter_exactQ (dc : DomClosed N L) {d₁ d' : Nat} (h₁ : j + 1 ≤ d₁) (le : d₁ ≤ d') : ∃ K',
    ∀ {S : List (Term × Term)}, AllEmpty Nd (TDH Nd L N d₁) exp S → NoArity S → ∀ {name : String} {x y : Term},
    FieldAj Nd L N j name x → FieldAj Nd L N j name y → HashD N (· ∈ L) x → HashD N (· ∈ L) y → ∀ m, K' ≤ m →
    ∃ w, Elixir.Module.Types.Descr.«bare_intersection/3» (D m) (.atom name) x y = .ok w ∧
      (kept (.atom name, w) = Bool.false → ∀ v, gdw (TDA Nd L N d') Nd exp (.map [(.atom name, x)]) v →
        gdw (TDA Nd L N d') Nd exp (.map [(.atom name, y)]) v → False) ∧
      (kept (.atom name, w) = Bool.true → ∃ bb : Bool,
        Elixir.Module.Types.Descr.«empty_key?/3» (D m) (.atom name) w (.map S) = .ok (boolAtom bb) ∧
        (bb = Bool.true ↔ ∀ v, gdw (TDA Nd L N d') Nd exp (.map [(.atom name, x)]) v →
          gdw (TDA Nd L N d') Nd exp (.map [(.atom name, y)]) v → False)) := by
  obtain ⟨KA, gcA, -⟩ := gclassA g no d'
  obtain ⟨K0, gcd0, -⟩ := gclass_depth g no j
  have gc0 := gclassH g no gcd0
  obtain ⟨KF, fe⟩ := field_exactQ g no dc h₁ le
  refine ⟨KF + 2, fun {S} hS hN {name x y} fx fy hx hy m hm => ?_⟩
  obtain ⟨w, run0, k0, -⟩ := fieldC_inter (FV := fun _ _ => True)
    (shapeOps gc0.ops.term (fun h => (tyBase gc0).shape h) 1) (funOps 0) (m := m) (by omega) fx fy
  obtain ⟨w', run1, -, sem⟩ := fieldC_inter (FV := FVal (TDA Nd L N d') (gdw (TDA Nd L N d') Nd exp))
    (groupOps gcA 1) gcA.fn.ops (m := m) (by omega) (fieldAj_up (by omega) fx) (fieldAj_up (by omega) fy)
  rw [run0] at run1; cases run1
  have semW : ∀ v, (gptW (TDA Nd L N d') Nd exp v).1.1 = name →
      dn name (keptO name w) (gptW (TDA Nd L N d') Nd exp v).1.2 =
        (dn name (some x) (gptW (TDA Nd L N d') Nd exp v).1.2 &&
          dn name (some y) (gptW (TDA Nd L N d') Nd exp v).1.2) :=
    fun v hn => sem _ (by rw [← hn]; exact (gptW _ _ _ v).2.2)
  refine ⟨w, run0, fun kf v hvx hvy => ?_, fun kt => ?_⟩
  · obtain ⟨hn, dx⟩ := (single_gdw gcA v).mp hvx
    obtain ⟨-, dy⟩ := (single_gdw gcA v).mp hvy
    have hs := semW v hn
    rw [keptO_false kf, dn_none, dx, dy] at hs
    cases hs
  · have hw : HashD N (· ∈ L) w := (kind3_hashD g.hN (fun v h => g.leaf v h) m).2.1 _ _ _ _ run0 (.atom _) hx hy
    obtain ⟨bb, rbb, sbb⟩ := fe hS hN (k0 kt).1 hw
    refine ⟨bb, rbb m (by omega), sbb.trans ⟨fun h v hvx hvy => ?_, fun h v hv => ?_⟩⟩
    · obtain ⟨hn, dx⟩ := (single_gdw gcA v).mp hvx
      obtain ⟨-, dy⟩ := (single_gdw gcA v).mp hvy
      have hs := semW v hn
      rw [keptO_true kt, dx, dy] at hs
      exact h v ((single_gdw gcA v).mpr ⟨hn, hs⟩)
    · obtain ⟨hn, dw⟩ := (single_gdw gcA v).mp hv
      have hs := semW v hn
      rw [keptO_true kt, dw] at hs
      have dx : dn name (some x) (gptW (TDA Nd L N d') Nd exp v).1.2 = Bool.true := by
        cases h₁ : dn name (some x) (gptW (TDA Nd L N d') Nd exp v).1.2
        · rw [h₁] at hs; simp at hs
        · rfl
      have dy : dn name (some y) (gptW (TDA Nd L N d') Nd exp v).1.2 = Bool.true := by
        cases h₁ : dn name (some y) (gptW (TDA Nd L N d') Nd exp v).1.2
        · rw [h₁] at hs; simp at hs
        · rfl
      exact h v ((single_gdw gcA v).mpr ⟨hn, dx⟩) ((single_gdw gcA v).mpr ⟨hn, dy⟩)

/-- The lazy disjointness check of two pure structural fields decides whether they, as maps with that field only,
are disjoint, under seen sets whose pure keys hold no values. -/
theorem lazy_single_exact {d₁ d' : Nat} (h₁ : j + 1 ≤ d₁) (le : d₁ ≤ d') : ∃ K',
    ∀ {S : List (Term × Term)}, AllEmpty Nd (TDH Nd L N d₁) exp S → ∀ {name : String} {x y : Term},
    LazyKey (.atom name) → FieldAj Nd L N j name x → FieldAj Nd L N j name y → HashD N (· ∈ L) x →
    HashD N (· ∈ L) y →
    ∃ b : Bool, (∀ m, K' ≤ m →
        Elixir.Module.Types.Descr.«bdd_disjoint?/4» (D m) (.atom name) x y (.map S) = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ ∀ v, gdw (TDA Nd L N d') Nd exp (.map [(.atom name, x)]) v →
        gdw (TDA Nd L N d') Nd exp (.map [(.atom name, y)]) v → False) := by
  obtain ⟨K0, gcd0, -⟩ := gclass_depth g no j
  have gc0 := gclassH g no gcd0
  obtain ⟨KD, gcdD, -⟩ := gclass_depth g no d₁
  have gcD := gclassH g no gcdD
  obtain ⟨KE, ex⟩ := pure_exact g no le
  refine ⟨K0 + 5, fun {S} hS {name x y} lz fx fy hx hy => ?_⟩
  have nf : name ≠ "fun" := by rcases lazyKey_iff.mp lz with rfl | rfl | rfl <;> simp
  obtain ⟨b, rb⟩ := lazy_disj_total gc0 gc0.ops ⟨gc0.diff⟩ gc0.jops (fieldC_funTop_of fx nf)
    (fieldC_funTop_of fy nf) lz S
  refine ⟨b, rb, ?_⟩
  have hX : TDH Nd L N d₁ (.map [(.atom name, x)]) := tdh_le h₁ (single_tdh fx nf hx)
  have hY : TDH Nd L N d₁ (.map [(.atom name, y)]) := tdh_le h₁ (single_tdh fy nf hy)
  obtain ⟨s₁, rs⟩ := gcD.jops.disj hX hY S
  let m := K0 + 5 + KD + 3 + KE + 6
  have ss := (ex hS).2.1.disj hX hY rfl (by omega) (rs m (by omega))
  rw [← ss]
  have sX := single_descrC fx
  have sY := single_descrC fy
  have walk := rs m (by omega)
  dsimp only at walk
  rw [disj_seen_walk_le _ _ sX.static sY.static (map_size_single _ _) (map_size_single _ _) (by omega)] at walk
  have walk' := not_bool_run walk
  have ex' := walk_disj_exact (K0 + 5) [(.atom name, y)] (.map S)
    (fun k x' y' => ∀ d'', K0 + 5 ≤ d'' →
      Elixir.Module.Types.Descr.«bdd_disjoint?/4» (D d'') k x' y' (.map S) = .ok (.atom "true"))
    (mapEntries [(.atom name, x)]) (descrC_keys sX)
    (fun e me y' hy' => by
      have he := List.mem_singleton.mp (mem_of_mem_mapEntries me)
      subst he
      simp only at hy' ⊢
      rw [lookup_single_self] at hy'
      cases hy'
      exact ⟨fun _ => ⟨b, rb⟩, fun nl => absurd lz nl⟩)
    (fun e me y' hy' o => by
      have he := List.mem_singleton.mp (mem_of_mem_mapEntries me)
      subst he
      simp only at hy' o ⊢
      rw [lookup_single_self] at hy'
      cases hy'
      obtain ⟨d'', hd'', r⟩ := o.1 lz
      have r' : Except.ok (boolAtom b) = Except.ok (Term.atom "true") := (rb d'' hd'').symm.trans r
      have : b = Bool.true := by cases b <;> simp_all [boolAtom]
      subst this
      exact fun d₂ hd₂ => rb d₂ hd₂)
    (fun e me y' hy' q d'' hd'' => ⟨fun _ => q d'' hd'', fun nl => by
      have he := List.mem_singleton.mp (mem_of_mem_mapEntries me)
      subst he
      exact absurd lz nl⟩)
    (m := m) (by have := descrC_six sX; omega) walk'
  obtain ⟨e, me, qe, exv⟩ := lookup_entry (lookup_single_self name x)
  have e1 : e.1 = .atom name := by simpa using Lynx.Term.compareExact_eq_symm qe
  constructor
  · intro hb
    subst hb
    have := ex'.mpr (fun e' me' y' hy' => by
      have he := List.mem_singleton.mp (mem_of_mem_mapEntries me')
      subst he
      simp only at hy' ⊢
      rw [lookup_single_self] at hy'
      cases hy'
      exact fun d₂ hd₂ => rb d₂ hd₂)
    cases s₁ <;> simp_all
  · intro hs
    subst hs
    have q := ex'.mp rfl e me y (by rw [e1, lookup_single_self])
    rw [e1, exv] at q
    have := (rb m (by omega)).symm.trans (q m (by omega))
    cases b <;> simp_all [boolAtom]

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

section
variable {Nd L : List Term} {N K j : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp)
include g no

/-- `disjoint_seen?/3` decides disjointness of the types with arrows between pure types, under seen sets whose pure
keys hold no values and that hold no BDD keyed by an arity, when the arrows of the deep invariant have domains under
it. -/
theorem arrow_disjQ (dc : DomClosed N L) {d₁ d' : Nat} (h₁ : j + 1 ≤ d₁) (le : d₁ ≤ d') : ∃ K',
    ∀ {S : List (Term × Term)}, AllEmpty Nd (TDH Nd L N d₁) exp S → NoArity S →
    ∀ {a b : Term} {m : Nat} {s : Bool}, TDQ Nd L N j a → TDQ Nd L N j b → K' ≤ m →
    Elixir.Module.Types.Descr.«disjoint_seen?/3» (D m) a b (.map S) = .ok (boolAtom s) →
    (s = Bool.true ↔ ∀ v, gdw (TDA Nd L N d') Nd exp a v → gdw (TDA Nd L N d') Nd exp b v → False) := by
  obtain ⟨KA, gcA, -⟩ := gclassA g no d'
  obtain ⟨K1, qi⟩ := tdq_inter g no (j := j)
  obtain ⟨K0, gcd0, -⟩ := gclass_depth g no j
  have gc0 := gclassH g no gcd0
  obtain ⟨KM, em⟩ := arrow_emptyQ g no dc h₁ le
  obtain ⟨KI, fi⟩ := field_inter_exactQ g no dc h₁ le
  obtain ⟨KL, ls⟩ := lazy_single_exact g no h₁ le
  have hKA := gcA.hK
  refine ⟨KA + K1 + KM + KI + KL + 10, fun {S} hS hN {a b m s} ha hb hm run => ?_⟩
  have up : ∀ {x}, TDQ Nd L N j x → TDA Nd L N d' x := fun h => tda_mono (by omega) (tdq_tda h)
  have viaInter : (Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b).bind
      (fun c => Elixir.Module.Types.Descr.«empty_seen?/2» (D m) c (.map S)) = .ok (boolAtom s) →
      (s = Bool.true ↔ ∀ v, gdw (TDA Nd L N d') Nd exp a v → gdw (TDA Nd L N d') Nd exp b v → False) := by
    intro r
    obtain ⟨c, hc, runc⟩ := qi ha hb
    obtain ⟨c', -, runc', semc⟩ := eld_inter gcA (up ha) (up hb)
    have : c = c' := by have := (runc m (by omega)).symm.trans (runc' m (by omega)); cases this; rfl
    subst this
    rw [runc m (by omega)] at r
    obtain ⟨bE, rE, sE⟩ := em hS hN hc
    have e := (rE m (by omega)).symm.trans r
    have : bE = s := by cases bE <;> cases s <;> simp_all [boolAtom]
    subst this
    rw [sE]
    exact ⟨fun h v hva hvb => h v ((semc v).mpr ⟨hva, hvb⟩), fun h v hv => h v ((semc v).mp hv).1 ((semc v).mp hv).2⟩
  rcases gcA.cases (up ha) with ea | mn | ⟨A, rfl, -⟩
  · subst ea; rw [disj_seen_nonmap_l _ _ _ (fun X h => by cases h)] at run; exact viaInter run
  · obtain ⟨k, x, S', e⟩ := gcA.shape _ mn
    rw [disj_seen_nonmap_l _ _ _ (fun X h => by rw [e] at h; cases h)] at run; exact viaInter run
  rcases gcA.cases (up hb) with eb | mn | ⟨B, rfl, -⟩
  · subst eb; rw [disj_seen_nonmap_r _ _ _ (fun X h => by cases h)] at run; exact viaInter run
  · obtain ⟨k, x, S', e⟩ := gcA.shape _ mn
    rw [disj_seen_nonmap_r _ _ _ (fun X h => by rw [e] at h; cases h)] at run; exact viaInter run
  obtain ⟨sA, hA⟩ := tdq_map gc0 ha
  obtain ⟨sB, hB⟩ := tdq_map gc0 hb
  let Q : Term → Term → Term → Prop := fun k x y => ∀ v, gdw (TDA Nd L N d') Nd exp (.map [(k, x)]) v →
    gdw (TDA Nd L N d') Nd exp (.map [(k, y)]) v → False
  have calls : ∀ {X Y : List (Term × Term)},
      DescrC (FunA (TDH Nd L N j)) (TField (TDH Nd L N j)) (LF (TDH Nd L N j)) (MField (TDH Nd L N j)) X →
      HashD N (· ∈ L) (.map X) →
      DescrC (FunA (TDH Nd L N j)) (TField (TDH Nd L N j)) (LF (TDH Nd L N j)) (MField (TDH Nd L N j)) Y →
      HashD N (· ∈ L) (.map Y) → ∀ e ∈ mapEntries X, ∀ y, mapLookup Y e.1 = some y →
      DisjTot (KI + KL) (.map S) e.1 e.2 y ∧ (DisjOut (KI + KL) (.map S) e.1 e.2 y → Q e.1 e.2 y) ∧
        (Q e.1 e.2 y → ∀ d'', KI + KL ≤ d'' → DisjAll d'' (.map S) e.1 e.2 y) := by
    intro X Y sX hX sY hY e me y hy
    obtain ⟨k, x⟩ := e
    have hx : mapLookup X k = some x := mapLookup_of_mem_mapEntries me
    obtain ⟨name, -, rfl⟩ := sX.keys k (by simp [hx])
    simp only at hy ⊢
    have fx := sX.fields name x hx
    have fy := sY.fields name y hy
    have hxH := hashD_mapLookup (hashD_map.mp hX) hx
    have hyH := hashD_mapLookup (hashD_map.mp hY) hy
    by_cases lz : LazyKey (.atom name)
    · obtain ⟨b, rb, sb⟩ := ls hS lz fx fy hxH hyH
      refine ⟨⟨fun _ => ⟨b, fun d'' hd => rb d'' (by omega)⟩, fun nl => absurd lz nl⟩, fun o => ?_,
        fun q d'' hd => ⟨fun _ => ?_, fun nl => absurd lz nl⟩⟩
      · obtain ⟨d'', hd, r⟩ := o.1 lz
        have r' : Except.ok (boolAtom b) = Except.ok (Term.atom "true") := (rb d'' (by omega)).symm.trans r
        have : b = Bool.true := by cases b <;> simp_all [boolAtom]
        exact sb.mp this
      · have := rb d'' (by omega)
        rw [sb.mpr q] at this
        exact this
    · refine ⟨⟨fun l => absurd l lz, fun _ d'' hd => ?_⟩, fun o => ?_,
        fun q d'' hd => ⟨fun l => absurd l lz, fun _ => ?_⟩⟩
      · obtain ⟨w, rw, -, kt⟩ := fi hS hN fx fy hxH hyH d'' (by omega)
        exact ⟨w, rw, fun k => let ⟨bb, r, _⟩ := kt k; ⟨bb, r⟩⟩
      · obtain ⟨d'', hd, w, r, o'⟩ := o.2 lz
        obtain ⟨w', r', kf, kt⟩ := fi hS hN fx fy hxH hyH d'' (by omega)
        rw [r] at r'; cases r'
        cases kw : kept (.atom name, w)
        · exact kf kw
        · obtain ⟨bb, rbb, sbb⟩ := kt kw
          rcases o' with o' | o'
          · rw [kw] at o'; cases o'
          · rw [rbb] at o'
            exact sbb.mp (by cases bb <;> simp_all [boolAtom])
      · obtain ⟨w, r, kf, kt⟩ := fi hS hN fx fy hxH hyH d'' (by omega)
        refine ⟨w, r, ?_⟩
        cases kw : kept (.atom name, w)
        · exact Or.inl rfl
        · obtain ⟨bb, rbb, sbb⟩ := kt kw
          rw [sbb.mpr q] at rbb
          exact Or.inr rbb
  obtain ⟨sa, hsa⟩ : ∃ sa : Int, Erlang.erlang.«map_size/1» (.map A) = .ok (.integer sa) :=
    ⟨_, by simp [Erlang.erlang.«map_size/1»]; rfl⟩
  obtain ⟨sb, hsb⟩ : ∃ sb : Int, Erlang.erlang.«map_size/1» (.map B) = .ok (.integer sb) :=
    ⟨_, by simp [Erlang.erlang.«map_size/1»]; rfl⟩
  have flip : ∀ (s : Bool), (!s) = Bool.false ↔ s = Bool.true := fun s => by cases s <;> simp
  by_cases gt : sa > sb
  · rw [disj_seen_walk_gt _ _ sA.static sB.static hsa hsb gt] at run
    have walk := not_bool_run run
    have ex' := walk_disj_exact (KI + KL) A (.map S) Q (mapEntries B) (descrC_keys sB)
      (fun e me y hy => (calls sB hB sA hA e me y hy).1) (fun e me y hy => (calls sB hB sA hA e me y hy).2.1)
      (fun e me y hy => (calls sB hB sA hA e me y hy).2.2) (m := m) (by have := descrC_six sB; omega) walk
    rw [← flip, ex']
    exact (entries_disj_iff gcA sB.keys).trans
      ⟨fun h v va vb => h v vb va, fun h v vb va => h v va vb⟩
  · rw [disj_seen_walk_le _ _ sA.static sB.static hsa hsb gt] at run
    have walk := not_bool_run run
    have ex' := walk_disj_exact (KI + KL) B (.map S) Q (mapEntries A) (descrC_keys sA)
      (fun e me y hy => (calls sA hA sB hB e me y hy).1) (fun e me y hy => (calls sA hA sB hB e me y hy).2.1)
      (fun e me y hy => (calls sA hA sB hB e me y hy).2.2) (m := m) (by have := descrC_six sA; omega) walk
    rw [← flip, ex']
    exact entries_disj_iff gcA sA.keys

/-- The types whose function fields are arrows between pure types of depth `j` are exact element types under
seen sets whose pure keys hold no values and that hold no BDD keyed by an arity, for the semantics of the types with
arrows of any larger depth, when the arrows of the deep invariant have domains under it: emptiness, inclusion,
`subtype?/3`, and disjointness decide what values they hold. -/
theorem arrow_exactQ (dc : DomClosed N L) {d₁ d' : Nat} (h₁ : j + 1 ≤ d₁) (le : d₁ ≤ d') : ∃ K',
    ∀ {S : List (Term × Term)}, AllEmpty Nd (TDH Nd L N d₁) exp S → NoArity S →
    ElemSemS (TDQ Nd L N j) K' GW (gdw (TDA Nd L N d') Nd exp) (· = S) ∧
      ElemDisjSem (TDQ Nd L N j) K' GW (gdw (TDA Nd L N d') Nd exp) (· = S) ∧
      ∀ {a b : Term} {m : Nat} {s : Bool}, TDQ Nd L N j a → TDQ Nd L N j b → K' ≤ m →
        Elixir.Module.Types.Descr.«subtype?/3» (D m) a b (.map S) = .ok (boolAtom s) →
        (s = Bool.true ↔ ∀ w, gdw (TDA Nd L N d') Nd exp a w → gdw (TDA Nd L N d') Nd exp b w) := by
  obtain ⟨KA, gcA, -⟩ := gclassA g no d'
  obtain ⟨KM, em⟩ := arrow_emptyQ g no dc h₁ le
  obtain ⟨KS, es⟩ := arrow_subQ g no dc h₁ le
  obtain ⟨KJ, ej⟩ := arrow_disjQ g no dc h₁ le
  have hKA := gcA.hK
  have up : ∀ {x}, TDQ Nd L N j x → TDA Nd L N d' x := fun h => tda_mono (by omega) (tdq_tda h)
  refine ⟨KA + KM + KS + KJ + 3, fun {S} hS hN => ?_⟩
  have sem : ElemSemS (TDQ Nd L N j) (KA + KM + KS + KJ + 3) GW (gdw (TDA Nd L N d') Nd exp) (· = S) := {
    term := fun v => (tyBase gcA).den_term v
    inter := fun {a b c m} ha hb hm run v => by
      obtain ⟨c', -, runc', semc⟩ := eld_inter gcA (up ha) (up hb)
      have := run.symm.trans (runc' m (by omega)); cases this
      exact semc v
    diff := fun {a b c m} ha hb hm run v => by
      obtain ⟨c', -, runc', semc⟩ := eld_diff gcA (up ha) (up hb)
      have := run.symm.trans (runc' m (by omega)); cases this
      exact semc v
    resp := fun he he' c d => gdw_resp gcA (up he) (up he') c _ d
    empty := fun {a S' m b} ha hS' hm run => by
      subst hS'
      obtain ⟨bE, rE, sE⟩ := em hS hN ha
      have e := (rE m (by omega)).symm.trans run
      have : bE = b := by cases bE <;> cases b <;> simp_all [boolAtom]
      subst this
      exact sE
    inhabited := ⟨⟨.atm .nil, wf_atm _⟩⟩
    sub := fun {a b S' m s} ha hb hS' hm run => by
      subst hS'
      exact es hS hN ha hb (by omega) run }
  refine ⟨sem, ⟨fun {a b S' m s} ha hb hS' hm run => by subst hS'; exact ej hS hN ha hb (by omega) run⟩,
    fun {a b m s} ha hb hm run => ?_⟩
  obtain ⟨A, uA, sA, hA, eA⟩ := unfQ g no (d' := d') (by omega) ha
  obtain ⟨B, uB, sB, hB, eB⟩ := unfQ g no (d' := d') (by omega) hb
  rw [unf_sub3 _ (uA m (by omega)) (uB m (by omega)) sA.static sB.static] at run
  rw [sem.static_sub (a := .map A) (b := .map B) (Or.inr ⟨⟨A, rfl, sA⟩, hA⟩) (Or.inr ⟨⟨B, rfl, sB⟩, hB⟩) rfl hm run]
  exact ⟨fun h w hw => (eB w).mpr (h w ((eA w).mp hw)), fun h w hw => (eB w).mp (h w ((eA w).mpr hw))⟩

end

/-- Contractive equations without function constructors, whose arguments compare equal only when equal: for any
finitely many given terms, there is a deep invariant covering them such that, with no seen set, the emptiness,
inclusion, `subtype?/3`, and disjointness checks of the types whose function fields are arrows between pure types of
any depth `j` decide what values they hold, for the semantics of the types with arrows of any larger depth. -/
theorem arrow_exactQ_nil {k : Int} {S : List (Term × Term)} {A : List Term} (env : EnvOk False S A) {n : Term}
    (hn : VarOf S n) (dis : ArgsDistinct A n) (extra : List Term) :
    ∃ L N, (∀ t ∈ extra, HashD N (· ∈ L) t) ∧ ∀ j d', j + 1 ≤ d' → ∃ K,
      ElemSemS (TDQ (groupNodes k S A n) L N j) K GW
        (gdw (TDA (groupNodes k S A n) L N d') (groupNodes k S A n) nodeExp) (· = []) ∧
      ElemDisjSem (TDQ (groupNodes k S A n) L N j) K GW
        (gdw (TDA (groupNodes k S A n) L N d') (groupNodes k S A n) nodeExp) (· = []) ∧
      ∀ {a b : Term} {m : Nat} {s : Bool}, TDQ (groupNodes k S A n) L N j a → TDQ (groupNodes k S A n) L N j b →
        K ≤ m → Elixir.Module.Types.Descr.«subtype?/3» (D m) a b (.map []) = .ok (boolAtom s) →
        (s = Bool.true ↔ ∀ w, gdw (TDA (groupNodes k S A n) L N d') (groupNodes k S A n) nodeExp a w →
          gdw (TDA (groupNodes k S A n) L N d') (groupNodes k S A n) nodeExp b w) := by
  obtain ⟨L₀, N, g₀, hx⟩ := group_ok_ext (k := k) env hn extra
  obtain ⟨g, dc⟩ := group_dom g₀
  have no := nodesOk_of env hn dis g
  refine ⟨L₀ ++ domLits L₀, N, fun t mt => closed_mono (fun x m => List.mem_append_left _ m) (Nat.le_refl _) (hx t mt),
    fun j d' hd => ?_⟩
  obtain ⟨K, h⟩ := arrow_exactQ g no dc (j := j) (d₁ := j + 1) (Nat.le_refl _) hd
  exact ⟨K, h allEmpty_nil (fun e me => by simp at me)⟩

/-- The types whose function fields are arrows between the group's own element types, with no seen set, for the
semantics of the types with arrows of any depth: the case `j = 0` of `arrow_exactQ_nil`. -/
theorem arrow_exact1_nil {k : Int} {S : List (Term × Term)} {A : List Term} (env : EnvOk False S A) {n : Term}
    (hn : VarOf S n) (dis : ArgsDistinct A n) (extra : List Term) :
    ∃ L N, (∀ t ∈ extra, HashD N (· ∈ L) t) ∧ ∀ d', 1 ≤ d' → ∃ K,
      ElemSemS (TDA (groupNodes k S A n) L N 1) K GW
        (gdw (TDA (groupNodes k S A n) L N d') (groupNodes k S A n) nodeExp) (· = []) ∧
      ElemDisjSem (TDA (groupNodes k S A n) L N 1) K GW
        (gdw (TDA (groupNodes k S A n) L N d') (groupNodes k S A n) nodeExp) (· = []) ∧
      ∀ {a b : Term} {m : Nat} {s : Bool}, TDA (groupNodes k S A n) L N 1 a → TDA (groupNodes k S A n) L N 1 b →
        K ≤ m → Elixir.Module.Types.Descr.«subtype?/3» (D m) a b (.map []) = .ok (boolAtom s) →
        (s = Bool.true ↔ ∀ w, gdw (TDA (groupNodes k S A n) L N d') (groupNodes k S A n) nodeExp a w →
          gdw (TDA (groupNodes k S A n) L N d') (groupNodes k S A n) nodeExp b w) := by
  obtain ⟨L, N, hx, h⟩ := arrow_exactQ_nil (k := k) env hn dis extra
  exact ⟨L, N, hx, fun d' hd => h 0 d' hd⟩

end Elixir.STTDescrProofsTest.Nest
