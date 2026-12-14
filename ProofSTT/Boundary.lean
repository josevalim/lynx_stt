import ProofSTT.Programs

/-! Boundaries between mathematical spaces, finite graph observations and
executable closures. -/
namespace ProofSTT
open Ty Cmd
universe u

/-- A decision procedure for *arbitrary* semantic inclusions would also have
to resolve arbitrary propositions supplied as predicates. -/
theorem sub_encodes (p : Prop) : (Ty.any ⊑ (fun _ : Unit => p)) ↔ p :=
  ⟨fun h => h () trivial,fun h _ _ => h⟩

/-- An extensional function space cannot be packed into its own carrier with
a universal, total application operation, even with just two possible answers. -/
theorem diagonal {D : Type u} (apply : D → D → Bool) :
    ¬ (∀ f : D → Bool, ∃ d, ∀ x, apply d x = f x) := by
  intro total
  obtain ⟨d,h⟩ := total (fun x => !(apply x x))
  have e := h d
  cases t : apply d d <;> simp [t] at e

theorem empty_domain (B C : VTy) : (Ty.empty ⇛ B) = (Ty.empty ⇛ C) := by
  apply Ty.ext
  all_goals exact fun _ h => ⟨h.1,fun _ e => False.elim e⟩

theorem graph_probe_distinguishes :
    ¬ Graph.arrow (Ty.empty : VTy) Ty.any ⊑ Graph.arrow Ty.empty Ty.empty :=
  fun h => (Graph.arrow_sub.mp h).2 .nil trivial

/-- The subtyping query is {f} ≤ ({f} → {nil}). -/
def query (f : Val) := one f ⊑ (one f ⇛ one .nil)

theorem query_iff (f : Val) (c : callable f) : query f ↔ (call f f).Runs .nil := by
  constructor
  · intro h
    obtain ⟨v,r,e⟩ := (h f rfl).2 f rfl
    exact (show v = .nil from e) ▸ r
  · intro r g e
    change g = f at e
    subst g
    refine ⟨c,fun x ex => ?_⟩
    change x = f at ex
    subst x
    exact ⟨.nil,r,rfl⟩

/-- Even this restricted family of queries has no total exact decider in
the object machine. A nil answer means yes. Other results mean no. -/
theorem no_runtime_decider :
    ¬ ∃ test : Val, ∀ f, callable f →
      ∃ v, (call test f).Runs v ∧ (v = .nil ↔ query f) := by
  rintro ⟨test,h⟩
  let body := Expr.ifNil (.app (.var 1) (.var 0)) (.atom "no") .nil
  let d := Val.closure body [test]
  obtain ⟨v,⟨n,r⟩,spec⟩ := h d trivial
  have evalTest : run (n+2) (eval [d,test] (.app (.var 1) (.var 0))) = some v := by
    exact mono (Nat.le_succ n) r
  have flip : (call d d).Runs (if isNil v then .atom "no" else .nil) := by
    refine ⟨n+4,?_⟩
    change run (n+3) (eval [d,test] body) = _
    rw [run,layer,evalTest]
    simp only [bind,Option.bind]
    split <;> rfl
  rw [query_iff d trivial] at spec
  by_cases e : v = .nil
  · have k := spec.mp e
    rw [e] at flip
    cases deterministic k flip
  · apply e
    apply spec.mpr
    cases v <;> first | exact flip | contradiction
end ProofSTT
