import ProofSTT.Foundation.Static
import ProofSTT.Foundation.ProgramProof

/-!
Two directions of separation. Finite graphs can record two different
answers to one input. Conversely one type quantifier can require a
nonempty set of observed inputs closed under x ↦ ([],x). No finite graph
satisfies that condition, but an ordinary identity closure does.
-/
namespace ProofSTT.Foundation.Static
open Ty Algebra.Static

def left := Form.arr .nil (.join .nil (.atom "other"))
def right := Form.join (.arr .nil .nil) (.arr .nil (.atom "other"))

theorem deterministic (ρ : Model) :
    (runtime left rfl).den ρ ⊑ (runtime right rfl).den ρ :=
  (D.distribute (Γ := []) (D.literal .nil) T.nil (.atom "other")).proves.valid ρ
    (by simp [Satisfies])

theorem not_graph (σ : Assignment) : ¬left.den σ ⊑ right.den σ := by
  let g : Graph Value := [(some .nil,some .nil),(some .nil,some (.atom "other"))]
  have h : Graph.arrow (one .nil) (one .nil ⋓ one (.atom "other")) g := by
    intro i o m _
    simp [g] at m
    rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl rfl
    · exact .inr rfl
  intro sub
  have p := sub (.graph (.of g))
  simp only [left,right,Form.den,Form.eval,arrow,Edges.get_of,Ty.join] at p
  rcases p h with l|r
  · have u := l _ _ (.tail _ (.head _)) rfl; contradiction
  · have u := r _ _ (.head _) rfl; contradiction

def infinite : Form := .meet (.arr .bot .bot)
  (.meet (.neg (.arr (.neg .bot) .bot))
    (.all (.join (.neg (.arr (.prod .nil (.var 0)) .bot)) (.arr (.var 0) .bot))))

def infiniteC : T := .meet (.arr .bot .bot)
  (.meet (.neg (.arr (.neg .bot) .bot))
    (.all (.join (.neg (.arr (.prod .nil (.var 0)) .bot)) (.arr (.var 0) .bot))))

theorem same_syntax : quantified infinite = some infiniteC ∧ infiniteC.scopedAt 0 := by decide

private def Seen (g : Graph Value) (x : Value) := ∃ o, (some x,o) ∈ g

private theorem forbidden (A : SetD) {g : Graph Value} (probe : Graph.arrow empty empty g) :
    Graph.arrow A empty g ↔ ∀ x, A x → ¬Seen g x := by
  constructor
  · rintro h x a ⟨o,k⟩
    have r := h _ _ k a
    cases o <;> exact r
  · intro h i o k m
    cases i with
    | none => exact probe _ _ k trivial
    | some x => exact (h x m ⟨_,k⟩).elim

private theorem input_value {g : Edges} {x : Value} (h : Seen g.get x) :
    x ∈ g.values := by
  obtain ⟨o,m⟩ := h
  cases g with
  | nil => contradiction
  | add i j g =>
    rcases List.mem_cons.mp m with e|k
    · have d : x ∈ i.values := by
        have u := (Prod.mk.inj e).1
        cases i <;> simp [Endpt.get] at u
        subst x; exact .head _
      exact List.mem_append_left _ (List.mem_append_left _ d)
    · exact List.mem_append_right _ (input_value (g := g) ⟨o,k⟩)

private theorem input_rank {g : Edges} {x} (h : Seen g.get x) :
    rank x < rank (.graph g) := by
  have l := input_value h
  exact smaller (y := .graph g) l

theorem finite_empty (σ : Assignment) : infinite.den σ ⊑ empty := by
  rintro v ⟨probe,nonempty,closed⟩
  cases v <;> try contradiction
  rename_i g
  change Graph.arrow empty empty g.get at probe
  change ¬Graph.arrow (∼ₜ empty) empty g.get at nonempty
  have first : ∃ x, Seen g.get x := by
    apply Classical.byContradiction
    exact fun n => nonempty ((forbidden _ probe).mpr (fun x _ m => n ⟨x,m⟩))
  have more (x) (m : Seen g.get x) : Seen g.get (.pair .nil x) := by
    have k : ¬Graph.arrow (product (one .nil) (one x)) empty g.get ∨
        Graph.arrow (one x) empty g.get := closed (one x)
    refine Classical.byContradiction fun n => ?_
    have poss : Graph.arrow (product (one .nil) (one x)) empty g.get := by
      apply (forbidden _ probe).mpr
      intro v u
      cases v <;> try contradiction
      obtain ⟨rfl,rfl⟩ := u
      exact n
    exact ((forbidden _ probe).mp (k.resolve_left (fun f => f poss))) x rfl m
  have unbounded (n : Nat) : ∃ x, Seen g.get x ∧ n ≤ rank x := by
    induction n with
    | zero => obtain ⟨x,u⟩ := first; exact ⟨x,u,Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨x,u,l⟩ := ih
      exact ⟨_,more x u,by simp; omega⟩
  obtain ⟨x,u,l⟩ := unbounded (rank (.graph g))
  exact Nat.not_lt_of_ge l (input_rank u)

theorem identity_infinite (ρ : Model) : infiniteC.den ρ (.closure (.var 0) []) := by
  refine ⟨⟨trivial,fun _ e => False.elim e⟩,?_,?_⟩
  · exact fun h => (h.2 .nil (fun z => z)).2 _ (Execution.identity _)
  · intro X
    apply Classical.or_iff_not_imp_left.mpr
    intro h
    refine ⟨trivial,fun x k => ?_⟩
    exact False.elim (((Classical.byContradiction h).2 (.cons .nil x) ⟨rfl,k⟩).2 _
      (Execution.identity _))

theorem quantifier_gap (ρ : Model) (σ : Assignment) :
    infinite.den σ ⊑ empty ∧ ¬infiniteC.den ρ ⊑ empty :=
  ⟨finite_empty σ,fun h => h _ (identity_infinite ρ)⟩

/-- A portable witness to failure of preservation, without a new rule
about infinite graphs. In the nonempty branch use the fresh singleton
to refute the ordinary arrow to bottom. -/
def observed {Γ : Context} {x a : T} (s : D Γ .truth x.single) (m : D Γ x a) :
    D Γ (.lam (.var 0)) (.neg (.arr a .bot)) := by
  apply D.disjoint
  have n := (D.idTotal (D.refl (Γ := Γ) x)).projectR
  exact ((D.arr m (D.refl .bot)).trans
    (D.unionR (.arr (.var 0) .bot) s (D.refl _) (D.refl _))).trans n.disjoint

def witness : D [] (.lam (.var 0)) infiniteC := by
  apply D.both (D.identity [] (D.refl _))
  apply D.both (observed (D.literal .nil) (D.greatest _))
  apply D.allR
  apply D.split (.var 0) .bot (D.inr (D.identity [] (D.hyp 0)))
  exact D.inl (observed (D.paired (D.literal .nil) (D.fresh _ _))
    (D.prod (D.refl _) (D.bound _ _).projectL))

theorem witness_accepted : witness.certificate.check := witness.checked rfl (by decide)

end ProofSTT.Foundation.Static
