module

public import Erlang.program
public import RecGroupGKeyA

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Splits of keys whose runs of `map_update_static_dnf/6` over the leveled classes of a group update with a
predicate `P`, the same at every call depth from a bound on (`GDnf`, the group form of the phase-1 `DnfPuts`): the
static splits, and the three forms of splits of gradual key types (optional atoms without a negated set, atoms
outside a negated set, required atoms inside one). -/

/-- The runs of `map_update_static_dnf/6` at a split `s` update with `P`, within `r` atoms of levels. -/
structure GDnf (s neg : Term) (r : Nat)
    (P : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop) : Prop where
  run : ∀ {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop},
    OptBase B V den K → MapEx B V den (K + 4) → OptBase Ty V den K → (∀ {i a}, F i a → F (i + 1) a) →
    (∀ {i a}, F i a → Ty a) → (∀ i, F i (.atom "term")) → (∀ i, F i (.map [])) →
    (∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S) → (∀ {a}, B a → F 0 a) →
    (∀ {a b}, B a → B b → (∀ v, den a v → den b v) → ∀ m, K ≤ m →
      Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (.atom "true")) →
    (∀ {x}, MField B x → ∀ w, denMF B den x w = denMF Ty den x w) →
    ∀ (bdd : Term) (lines : List Term), (∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) → lines ≠ [] →
    ∀ {v : Term}, B v → (v = .atom "term" ∨ ∃ Z, v = .map Z) →
    (∀ N, neg = .map N → (∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) ∧ ∃ ks : List String,
      (∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) (.map N) bdd =
        .ok (Term.list (ks.map Term.atom))) ∧ (∀ s ∈ ks, mapLookup N (.atom s) = none) ∧
      ∀ L ∈ lines, ∀ s, LineNames L s → mapLookup N (.atom s) ≠ none ∨ s ∈ ks) →
    negLvl lines + fcost lines + r + 1 ≤ M →
    ∃ Y f, (∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
        s (forceOp v) (.atom "false") (.atom "true") = .ok (.tuple #[.map [], Y, .nil, f])) ∧
      (f = .atom "true" ∨ ∀ w, ¬P den (fun u => ∃ L ∈ lines, InMLine den L u) v w) ∧
      ((Y = .map [] ∧ ∀ w, ¬P den (fun u => ∃ L ∈ lines, InMLine den L u) v w) ∨
        ∃ r, Y = .map [(.atom "map", r)] ∧ MField Ty r ∧ ∀ w, denMF Ty den r w = Bool.true ↔
          P den (fun u => ∃ L ∈ lines, InMLine den L u) v w)

theorem gdnf_mono {s neg : Term} {r r' : Nat}
    {P : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop}
    (h : GDnf s neg r P) (le : r ≤ r') : GDnf s neg r' P :=
  ⟨fun ob mz obT mono sub fT fN ops inB subcB cv bdd lines hl hne _ hv sv hneg hM =>
    h.run ob mz obT mono sub fT fN ops inB subcB cv bdd lines hl hne hv sv hneg (by omega)⟩

/-- Splits running alike update alike. -/
theorem gdnf_eq {s₁ s₂ neg : Term} {r : Nat}
    {P : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop}
    (h : ∀ m bdd dnf v, Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 1)) bdd dnf s₁ (forceOp v)
      (.atom "false") (.atom "true") = Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 1)) bdd dnf s₂
        (forceOp v) (.atom "false") (.atom "true")) (hP : GDnf s₂ neg r P) : GDnf s₁ neg r P := by
  refine ⟨?_⟩
  intro B Ty V den K M F ob mz obT mono sub fT fN ops inB subcB cv bdd lines hl hne v hv sv hneg hM
  obtain ⟨Y, f, run, h₁, h₂⟩ := hP.run ob mz obT mono sub fT fN ops inB subcB cv bdd lines hl hne hv sv hneg hM
  exact ⟨Y, f, fun n hn => by rw [h (n + 5)]; exact run n hn, h₁, h₂⟩

theorem gdnf_iff {s neg : Term} {r : Nat}
    {P Q : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop}
    (hP : GDnf s neg r P) (h : ∀ {V : Type} (den : Term → V → Prop) M v w, P den M v w ↔ Q den M v w) :
    GDnf s neg r Q := by
  refine ⟨?_⟩
  intro B Ty V den K M F ob mz obT mono sub fT fN ops inB subcB cv bdd lines hl hne v hv sv hneg hM
  obtain ⟨Y, f, run, h₁, h₂⟩ := hP.run ob mz obT mono sub fT fN ops inB subcB cv bdd lines hl hne hv sv hneg hM
  refine ⟨Y, f, run, h₁.imp id fun e w hw => e w ((h den _ v w).mpr hw), ?_⟩
  rcases h₂ with ⟨e, emp⟩ | ⟨r, e, fr, sr⟩
  · exact Or.inl ⟨e, fun w hw => emp w ((h den _ v w).mpr hw)⟩
  · exact Or.inr ⟨r, e, fr, fun w => (sr w).trans (h den _ v w)⟩

/-- Static splits update with their puts. -/
theorem gdnf_split {rs : List Term} {neg : Term} {ds : List Term} (ok : SplitOk rs neg ds)
    (nr : ∀ N, neg = .map N → rs = []) :
    GDnf (splitT rs neg ds) neg rs.length (fun den M v w => PutSem den M rs neg ds v w) :=
  ⟨fun ob mz obT mono sub fT fN ops inB subcB cv bdd lines hl hne _ hv sv hneg hM =>
    dnf_putPK ob mz obT mono sub fT fN ops inB subcB cv bdd lines hl hne hv sv ok nr hneg
      (by unfold dputLvl; exact hM)⟩

/-- Splits without a negated set put their optional atoms as required ones. -/
theorem gdnf_nil {rs os ds ods : List Term} (ok : SplitOk (rs ++ os) (.atom "nil") (ds ++ ods)) :
    GDnf (.tuple #[Term.list rs, Term.list os, .atom "nil", Term.list ds, Term.list ods]) (.atom "nil")
      (rs ++ os).length (PutAny [(rs ++ os, .atom "nil", ds ++ ods)]) := by
  have h₁ : GDnf (splitT (rs ++ os) (.atom "nil") (ds ++ ods)) (.atom "nil") (rs ++ os).length
      (fun den M v w => PutSem den M (rs ++ os) (.atom "nil") (ds ++ ods) v w) := gdnf_split ok fun N e => nomatch e
  have h₂ : GDnf (.tuple #[Term.list rs, Term.list os, .atom "nil", Term.list ds, Term.list ods]) (.atom "nil")
      (rs ++ os).length (fun den M v w => PutSem den M (rs ++ os) (.atom "nil") (ds ++ ods) v w) := by
    apply gdnf_eq _ h₁
    intro m bdd dnf v
    exact (dnf_domains (m + 1) bdd dnf _ _ _ ds ods v _).trans (dnf_optional m bdd dnf rs os (ds ++ ods) v _)
  exact gdnf_iff h₂ fun den M v w => (putAny_single (sp := (rs ++ os, .atom "nil", ds ++ ods)) den M v w).symm

/-- Splits of atoms outside a negated set. -/
theorem gdnf_neg {N : List (Term × Term)} {ds ods : List Term} (ok : SplitOk [] (.map N) (ds ++ ods)) :
    GDnf (.tuple #[.nil, .nil, .map N, Term.list ds, Term.list ods]) (.map N) 0
      (PutAny [([], .map N, ds ++ ods)]) := by
  have h₁ : GDnf (splitT [] (.map N) (ds ++ ods)) (.map N) ([] : List Term).length
      (fun den M v w => PutSem den M [] (.map N) (ds ++ ods) v w) := gdnf_split ok fun N e => rfl
  have h₂ : GDnf (.tuple #[.nil, .nil, .map N, Term.list ds, Term.list ods]) (.map N) 0
      (fun den M v w => PutSem den M [] (.map N) (ds ++ ods) v w) := by
    apply gdnf_eq _ h₁
    intro m bdd dnf v
    exact dnf_domains (m + 1) bdd dnf _ _ _ ds ods v _
  exact gdnf_iff h₂ fun den M v w => (putAny_single (sp := ([], .map N, ds ++ ods)) den M v w).symm

/-- Splits of required atoms inside a negated set, and of the atoms outside it. -/
theorem gdnf_req {A : List String} {N : List (Term × Term)} {ds ods : List Term}
    (hds : ∀ d ∈ ds ++ ods, ∃ s ∈ domainKinds, d = .atom s)
    (hat : .atom "atom" ∈ ds ++ ods) (hA : ∀ a ∈ A, mapLookup N (.atom a) ≠ none) :
    GDnf (.tuple #[Term.list (A.map Term.atom), .nil, .map N, Term.list ds, Term.list ods]) (.map N) A.length
      (PutAny [(A.map Term.atom, .atom "nil", []), ([], .map N, ds ++ ods)]) := by
  have h₁ : GDnf (.tuple #[Term.list (A.map Term.atom), .nil, .map N, Term.list (ds ++ ods), .nil]) (.map N)
      A.length (fun den M v w => PutSem den M (A.map Term.atom) (.atom "nil") [] v w ∨
        PutSem den M [] (.map N) (ds ++ ods) v w) := by
    refine ⟨?_⟩
    intro B Ty V den K M F ob mz obT mono sub fT fN ops inB subcB cv bdd lines hl hne v hv sv hneg hM
    obtain ⟨hNa, ks, hR, hks, lnKS⟩ := hneg N rfl
    have hM' : dputLvl lines (A.map Term.atom) ≤ M := by unfold dputLvl; simpa using hM
    have uS : ∀ (Mp : MW V → Prop) w, PutSem den Mp (A.map Term.atom) (.atom "nil") [] v w ↔
        UnionS den Mp (fun a => a ∈ A) v w := fun Mp w => by
      simp only [PutSem, List.mem_map, Term.atom.injEq, exists_eq_right, true_and, List.not_mem_nil, false_and,
        exists_false, or_false]
      constructor
      · rintro (h | ⟨N', e, -⟩)
        · exact h
        · cases e
      · exact Or.inl
    by_cases vne : ∃ x, den v x
    · obtain ⟨Y, run, h⟩ := negreq_static_dnfGK ob mz obT mono sub fT fN ops inB subcB cv bdd lines hl hne hv sv vne
        N hNa ks hR hks lnKS (ds ++ ods) hds hat A hA hM'
      refine ⟨Y, _, run, Or.inl rfl, ?_⟩
      have conv : ∀ w, (PutSem den (fun u => ∃ L ∈ lines, InMLine den L u) (A.map Term.atom) (.atom "nil") [] v w ∨
          PutSem den (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) (ds ++ ods) v w) ↔
          (UnionS den (fun u => ∃ L ∈ lines, InMLine den L u) (fun a => a ∈ A) v w ∨
            NegSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) (ds ++ ods) v w) := fun w => by
        rw [uS, putSem_neg vne]
      rcases h with ⟨rfl, emp⟩ | ⟨r, rfl, fr, sr⟩
      · exact Or.inl ⟨rfl, fun w hw => emp w ((conv w).mp hw)⟩
      · exact Or.inr ⟨r, rfl, fr, fun w => (sr w).trans (conv w).symm⟩
    · obtain ⟨Y, run, h⟩ := negreq_static_dnf_emptyGK ob mz obT mono sub fT fN ops inB subcB cv bdd lines hl hv vne
        N hNa ks hR hks (ds ++ ods) hds hat A hA hM'
      have none : ∀ w, ¬(PutSem den (fun u => ∃ L ∈ lines, InMLine den L u) (A.map Term.atom) (.atom "nil") [] v w ∨
          PutSem den (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) (ds ++ ods) v w) := fun w h =>
        h.elim (putSem_empty vne w) (putSem_empty vne w)
      refine ⟨Y, _, run, Or.inl rfl, ?_⟩
      rcases h with rfl | ⟨r, rfl, fr, sr⟩
      · exact Or.inl ⟨rfl, none⟩
      · exact Or.inr ⟨r, rfl, fr, fun w => by rw [sr w]; simp only [Bool.false_eq_true, false_iff]; exact none w⟩
  have h₂ : GDnf (.tuple #[Term.list (A.map Term.atom), .nil, .map N, Term.list ds, Term.list ods]) (.map N)
      A.length (fun den M v w => PutSem den M (A.map Term.atom) (.atom "nil") [] v w ∨
        PutSem den M [] (.map N) (ds ++ ods) v w) := by
    apply gdnf_eq _ h₁
    intro m bdd dnf v
    exact dnf_domains (m + 1) bdd dnf _ _ _ ds ods v _
  refine gdnf_iff h₂ ?_
  intro V den M v w
  simp [PutAny]

end Elixir.STTDescrProofsTest.Nest
