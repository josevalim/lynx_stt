module

public import Erlang.program
public import RecOptTower

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Plain intersections of types of three element classes: they keep the literals of their operands, so their map
fields have at most as many literals as both operands' together. -/

section
variable {E : Term → Prop}

/-- Plain unions of map fields keep their literals. -/
theorem bare_map_union_keep {x y w : Term} (fx : MField E x) (fy : MField E y) {d : Dispatcher}
    (run : Elixir.Module.Types.Descr.«bare_union/3» d (.atom "map") x y = .ok w) :
    ∀ ok : Term → Prop, OField ok x → OField ok y → OField ok w := by
  obtain ⟨r, run', -, keep, -⟩ := map_union_field (den := fun (_ : Term) (_ : Unit) => True) fx fy
  have e : Elixir.Module.Types.Descr.«bare_union/3» d (.atom "map") x y = .ok r := by
    simpa [Elixir.Module.Types.Descr.«bare_union/3»] using run'
  rw [e] at run
  cases run
  exact keep

/-- Plain intersections of map fields keep their literals. -/
theorem bare_map_inter_keep {x y w : Term} (fx : MField E x) (fy : MField E y) {d : Dispatcher}
    (run : Elixir.Module.Types.Descr.«bare_intersection/3» d (.atom "map") x y = .ok w) :
    ∀ ok : Term → Prop, OField ok x → OField ok y → OField ok w := by
  have run' : Elixir.Module.Types.Descr.«map_intersection/2» x y = .ok w := by
    simpa [Elixir.Module.Types.Descr.«bare_intersection/3»] using run
  intro ok ox oy
  rcases fx with ⟨k, rfl⟩ | wx
  · have e : Elixir.Module.Types.Descr.«map_intersection/2» (.tuple #[.integer k, .atom "open", .nil]) y = .ok y := by
      unfold Elixir.Module.Types.Descr.«map_intersection/2»; rfl
    rw [e] at run'; cases run'; exact oy
  have nx := not_top_of_ok wx mlit_not
  have oxB : Bdd ok x := ox.resolve_left fun ⟨k, e⟩ => nx _ e
  rcases fy with ⟨k, rfl⟩ | wy
  · have e : Elixir.Module.Types.Descr.«map_intersection/2» x (.tuple #[.integer k, .atom "open", .nil]) = .ok x := by
      unfold Elixir.Module.Types.Descr.«map_intersection/2»
      split
      · exact (nx _ rfl).elim
      · simp_all
      · rename_i h₁ h₂; exact (h₂ _ rfl).elim
    rw [e] at run'; cases run'; exact ox
  have ny := not_top_of_ok wy mlit_not
  have oyB : Bdd ok y := oy.resolve_left fun ⟨k, e⟩ => ny _ e
  obtain ⟨r, hr, okr, -⟩ := inter_ok wx wy
  rw [map_intersection_bdd nx ny, hr] at run'
  cases run'
  exact Or.inr (okr _ oxB oyB)

/-- Plain differences of map fields keep their literals. -/
theorem bare_map_diff_keep {x y w : Term} (fx : MField E x) (fy : MField E y) {d : Dispatcher}
    (run : Elixir.Module.Types.Descr.«bare_difference/3» d (.atom "map") x y = .ok w) :
    ∀ ok : Term → Prop, OField ok x → OField ok y → OField ok w := by
  have run' : Elixir.Module.Types.Descr.«map_difference/2» x y = .ok w := by
    simpa [Elixir.Module.Types.Descr.«bare_difference/3»] using run
  intro ok ox oy
  rcases fy with ⟨k, rfl⟩ | wy
  · have e : Elixir.Module.Types.Descr.«map_difference/2» x (.tuple #[.integer k, .atom "open", .nil]) =
        .ok (.atom "bdd_bot") := by unfold Elixir.Module.Types.Descr.«map_difference/2»; rfl
    rw [e] at run'; cases run'; exact Or.inr Bdd.bot
  have ny := not_top_of_ok wy mlit_not
  have oyB : Bdd ok y := oy.resolve_left fun ⟨k, e⟩ => ny _ e
  rcases fx with ⟨kt, rfl⟩ | wx
  · rcases wy.shape with rfl | rfl | ⟨k', a, b, rfl⟩ | ⟨h, lit, c, u, dd, rfl⟩
    · have e : Elixir.Module.Types.Descr.«map_difference/2» (.tuple #[.integer kt, .atom "open", .nil])
          (.atom "bdd_top") = .ok (.atom "bdd_bot") := by
        unfold Elixir.Module.Types.Descr.«map_difference/2»; simp [diff_leaf_top]
      rw [e] at run'; cases run'; exact Or.inr Bdd.bot
    · have e : Elixir.Module.Types.Descr.«map_difference/2» (.tuple #[.integer kt, .atom "open", .nil])
          (.atom "bdd_bot") = .ok (.tuple #[.integer kt, .atom "open", .nil]) := by
        unfold Elixir.Module.Types.Descr.«map_difference/2»; simp [diff_leaf_bot]
      rw [e] at run'; cases run'; exact ox
    all_goals
      obtain ⟨r, hr, keep, -⟩ := neg_ok wy
      rw [map_difference_neg ny _ rfl, hr] at run'
      cases run'
      exact Or.inr (keep _ oyB)
  · have nx := not_top_of_ok wx mlit_not
    have oxB : Bdd ok x := ox.resolve_left fun ⟨k, e⟩ => nx _ e
    obtain ⟨r, hr, keep, -⟩ := diff_ok wx wy
    rw [map_difference_bdd nx ny, hr] at run'
    cases run'
    exact Or.inr (keep _ oxB oyB)

/-- Map fields whose literals are among `U`. -/
abbrev MFU (E : Term → Prop) (U : List Term) (x : Term) : Prop := MField E x ∧ OField (· ∈ U) x

/-- The plain operations of map fields whose literals are among `U`. -/
theorem mapOpsU {V : Type} {den : Term → V → Prop} (K : Nat) (U : List Term) :
    KindOps K "map" (MFU E U) (ValMN E den) where
  resp := (mapOps (E := E) (den := den) K).resp
  wit := (mapOps (E := E) (den := den) K).wit
  top := fun t ht => by
    obtain ⟨f, l, s⟩ := (mapOps (E := E) (den := den) K).top t ht
    refine ⟨⟨f, ?_⟩, l, s⟩
    rcases ht with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨-, rfl⟩ <;> try simp at h
    exact Or.inl ⟨_, rfl⟩
  congr := fun fx fx' e p hp => (mapOps (E := E) (den := den) K).congr fx.1 fx'.1 e p hp
  union := fun fx fy => by
    obtain ⟨w, run, fw, sem, le⟩ := (mapOps (E := E) (den := den) K).union fx.1 fy.1
    exact ⟨w, run, ⟨fw, bare_map_union_keep fx.1 fy.1 (run K (Nat.le_refl _)) _ fx.2 fy.2⟩, sem, le⟩
  inter := fun fx fy => by
    obtain ⟨w, run, k, sem⟩ := (mapOps (E := E) (den := den) K).inter fx.1 fy.1
    exact ⟨w, run, fun kw => ⟨⟨(k kw).1, bare_map_inter_keep fx.1 fy.1 (run K (Nat.le_refl _)) _ fx.2 fy.2⟩,
      (k kw).2⟩, sem⟩
  diff := fun fx fy => by
    obtain ⟨w, run, k, sem⟩ := (mapOps (E := E) (den := den) K).diff fx.1 fy.1
    exact ⟨w, run, fun kw => ⟨⟨(k kw).1, bare_map_diff_keep fx.1 fy.1 (run K (Nat.le_refl _)) _ fx.2 fy.2⟩,
      (k kw).2⟩, sem⟩

end

/-- The plain operations of fields of three element classes, with map fields whose literals are among `U`. -/
theorem shapeOps3 {Et El Em : Term → Prop} (et : Et (.atom "term")) (el : El (.atom "term"))
    (shape : ∀ {a}, El a → a = .atom "term" ∨ (∃ X, a = .map X) ∨ IsNode a) (K : Nat) (U : List Term) :
    KindsOps K (TField Et) (LF El) (MFU Em U) (ValT Et (fun (_ : Term) (_ : Unit) => True))
      (ValLN El (fun (_ : Term) (_ : Unit) => True) (fun _ => False)) (ValMN Em (fun (_ : Term) (_ : Unit) => True)) :=
  ⟨tupleOps K ⟨et, fun _ => trivial, fun _ _ _ _ _ _ _ => trivial⟩,
    listOps K { term := el, den_term := fun _ => trivial, resp := fun _ _ _ _ _ _ _ => trivial, shape := shape }
      ⟨⟨[()], ()⟩, by simp, fun h => h⟩,
    mapOpsU K U⟩

section
variable {Nd L : List Term} {N K₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)
  (no : NodesOk FunTop Nd L N exp)
  (mfx : ∀ n ∈ Nd, exp n = .atom "term" ∨ ∃ X, exp n = .map X ∧ OMap Nd L N X)
  {Et El Em : Term → Prop} (e0t : ∀ {a}, E0 Nd L N a → Et a) (e0l : ∀ {a}, E0 Nd L N a → El a)
  {Ty : Term → Prop} {K : Nat} (gc : GClass FunTop Nd Ty exp K)
include g no mfx e0t e0l gc

/-- Plain intersections of types of three element classes are such types, with at most as many map literals as both
operands together. -/
theorem xcl3_bare_inter (et : Et (.atom "term")) (el : El (.atom "term"))
    (shape : ∀ {a}, El a → a = .atom "term" ∨ (∃ X, a = .map X) ∨ IsNode a)
    {H : Nat} (hH : L.length + 1 ≤ H) {a b c : Term} (ha : XCL3 Nd Et El Em H a) (hb : XCL3 Nd Et El Em H b)
    (tya : Ty a) (tyb : Ty b) {K' : Nat} (hK' : 3 ≤ K')
    (runc : ∀ m, K' ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c) :
    XCL3 Nd Et El Em (H + H + 1) c := by
  have up : ∀ {x}, XCL3 Nd Et El Em H x → XCL3 Nd Et El Em (H + H + 1) x := fun h => xcl3_mono id id id (by omega) h
  by_cases ta : a = .atom "term"
  · subst ta
    have e := (runc K' (Nat.le_refl _)).symm.trans (by unfold Elixir.Module.Types.Descr.«bare_intersection/2»; rfl)
    cases e; exact up hb
  by_cases tb : b = .atom "term"
  · subst tb
    have e := (runc K' (Nat.le_refl _)).symm.trans (inter_term_right _ _)
    cases e; exact up ha
  obtain ⟨A, uA, sA, -⟩ := xcl3_unfT g no mfx e0t e0l gc hH ha tya
  obtain ⟨B, uB, sB, -⟩ := xcl3_unfT g no mfx e0t e0l gc hH hb tyb
  have lits : ∀ {X : List (Term × Term)}, DescrC FunTop (TField Et) (LF El) (MFL Em H) X →
      ∃ U : List Term, U.length ≤ H ∧ ∀ z, mapLookup X (.atom "map") = some z → OField (· ∈ U) z := by
    intro X sX
    cases hz : mapLookup X (.atom "map") with
    | none => exact ⟨[], by simp, fun z h => by cases h⟩
    | some z =>
      obtain ⟨U, lU, wU⟩ := (fieldC_map (sX.fields "map" z hz)).2
      exact ⟨U, lU, fun z' h => by cases h; exact Or.inr wU⟩
  obtain ⟨UA, lA, hUA⟩ := lits sA
  obtain ⟨UB, lB, hUB⟩ := lits sB
  have toU : ∀ {X : List (Term × Term)} {U' : List Term}, DescrC FunTop (TField Et) (LF El) (MFL Em H) X →
      (∀ z, mapLookup X (.atom "map") = some z → OField (· ∈ U') z) →
      DescrC FunTop (TField Et) (LF El) (MFU Em U') X := by
    intro X U' sX hU
    refine ⟨sX.keys, fun name z hz => ?_⟩
    rcases sX.fields name z hz with ⟨rfl, f⟩ | ⟨rfl, f⟩ | ⟨rfl, f⟩ | ⟨rfl, f⟩ | ⟨rfl, f⟩ | ⟨rfl, f⟩
    · exact Or.inl ⟨rfl, f⟩
    · exact Or.inr (Or.inl ⟨rfl, f⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, f⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, f⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, f⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, f.1, hU z hz⟩))))
  have sA' := toU (U' := UA ++ UB) sA fun z hz => OField.mono (fun _ h => List.mem_append_left _ h) (hUA z hz)
  have sB' := toU (U' := UA ++ UB) sB fun z hz => OField.mono (fun _ h => List.mem_append_right _ h) (hUB z hz)
  have fc : FunCOps 1 FunTop True := (funTop_class (E := Et)).ops
  obtain ⟨I, runI, sI, -⟩ := descr_inter (FV := fun _ _ => True) (shapeOps3 (Em := Em) et el shape 1 (UA ++ UB)) fc
    (m := K' + 2) (by omega) sA' sB'
  have h1 : Elixir.Module.Types.Descr.«bare_intersection/2» (D (K' + 3)) a b = .ok (.map I) := by
    rw [unf_inter _ (uA _ (by omega)) (uB _ (by omega)) ta tb]; exact runI
  have e := (runc (K' + 3) (by omega)).symm.trans h1
  cases e
  refine Or.inr (Or.inr ⟨I, rfl, ⟨sI.keys, fun name z hz => ?_⟩⟩)
  rcases sI.fields name z hz with ⟨rfl, f⟩ | ⟨rfl, f⟩ | ⟨rfl, f⟩ | ⟨rfl, f⟩ | ⟨rfl, f⟩ | ⟨rfl, f⟩
  · exact Or.inl ⟨rfl, f⟩
  · exact Or.inr (Or.inl ⟨rfl, f⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, f⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, f⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, f⟩))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, f.1, ?_⟩))))
    exact (ofield_litsLe f.2).mono (by simp; omega)

end

end Elixir.STTDescrProofsTest.Nest
