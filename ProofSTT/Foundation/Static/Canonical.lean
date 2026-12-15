import ProofSTT.Foundation.Static.Fragment
import ProofSTT.Algebra.Static.Enumeration

/-!
An extensional presentation of the finite-relation domain, with no
observer. Finite relations are lists in strictly decreasing order of an
injective edge numbering. Canonicalization removes all repetitions.
-/
namespace ProofSTT.Foundation.Static.Relation
open Ty Algebra.Static
abbrev Edge := Option Value × Option Value

def endpoint : Option Value → Nat
  | none => 0
  | some v => code v + 1

def index (e : Edge) := Algebra.Upper.pack (endpoint e.1) (endpoint e.2)

theorem endpoint_inj {x y : Option Value} (h : endpoint x = endpoint y) : x = y := by
  cases x <;> cases y <;> simp only [endpoint,Nat.succ.injEq] at h <;> first
  | rfl
  | contradiction
  | exact congrArg some (code_inj h)

theorem index_inj : Function.Injective index := by
  intro x y h
  obtain ⟨l,r⟩ := Algebra.Upper.pack_eq.mp h
  exact Prod.ext (endpoint_inj l) (endpoint_inj r)

def Ordered (g : Graph Value) := g.Pairwise fun a b => index b < index a

def add (e : Edge) : Graph Value → Graph Value
  | [] => [e]
  | x::xs =>
    if index x < index e then e::x::xs
    else if index e = index x then x::xs else x::add e xs

theorem mem_add (a e : Edge) (g : Graph Value) : a ∈ add e g ↔ a = e ∨ a ∈ g := by
  induction g with
  | nil => simp [add]
  | cons x xs ih =>
    rw [add]
    split
    · exact List.mem_cons
    · split
      · rename_i h; obtain rfl := index_inj h; simp
      · simp only [List.mem_cons,ih,or_left_comm]

theorem ordered_add (e : Edge) {g} (h : Ordered g) : Ordered (add e g) := by
  induction g with
  | nil => simp [add, Ordered]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp h
    rw [add]
    split
    · rename_i k
      apply List.pairwise_cons.mpr
      refine ⟨?_,h⟩
      intro y m
      rcases List.mem_cons.mp m with rfl|u
      · exact k
      · exact Nat.lt_trans (a y u) k
    · split
      · exact h
      · apply List.pairwise_cons.mpr
        refine ⟨?_,ih b⟩
        intro y m
        rcases (mem_add ..).mp m with rfl|u
        · omega
        · exact a y u

def canonicalize (g : Graph Value) : Graph Value := g.foldr add []

@[simp] theorem mem_canonicalize (e : Edge) (g : Graph Value) :
    e ∈ canonicalize g ↔ e ∈ g := by
  induction g with
  | nil => rfl
  | cons x xs ih => exact (mem_add ..).trans ((or_congr Iff.rfl ih).trans List.mem_cons.symm)

theorem ordered (g : Graph Value) : Ordered (canonicalize g) := by
  induction g with
  | nil => exact List.Pairwise.nil
  | cons _ _ ih => exact ordered_add _ ih

/-- Two ordered representations of the same finite relation coincide. -/
theorem ext {g h : Graph Value} (p : Ordered g) (q : Ordered h)
    (w : ∀ e, e ∈ g ↔ e ∈ h) : g = h := by
  induction g generalizing h with
  | nil =>
    cases h with
    | nil => rfl
    | cons x xs => exact False.elim (List.not_mem_nil ((w x).mpr (.head _)))
  | cons x xs ih =>
    cases h with
    | nil => exact False.elim (List.not_mem_nil ((w x).mp (.head _)))
    | cons y ys =>
      obtain ⟨a,b⟩ := List.pairwise_cons.mp p
      obtain ⟨c,d⟩ := List.pairwise_cons.mp q
      have u := List.mem_cons.mp ((w x).mp (.head _))
      have v := List.mem_cons.mp ((w y).mpr (.head _))
      have k : x = y := by
        rcases u with h|m
        · exact h
        rcases v with h|n
        · exact h.symm
        · exact False.elim (Nat.lt_asymm (a y n) (c x m))
      subst y
      apply congrArg (List.cons x)
      apply ih b d
      intro e
      by_cases l : e = x
      · subst e
        exact iff_of_false (fun m => Nat.lt_irrefl _ (a _ m)) (fun m => Nat.lt_irrefl _ (c _ m))
      · simpa only [List.mem_cons,l,false_or] using w e

theorem arrow_iff (g : Graph Value) (A B : SetD) :
    Graph.arrow A B (canonicalize g) ↔ Graph.arrow A B g := by
  simp only [Graph.arrow,mem_canonicalize]

def graph (g : Graph Value) := Value.graph (Edges.of (canonicalize g))

theorem graph_eq (g h : Graph Value) : graph g = graph h ↔ ∀ e, e ∈ g ↔ e ∈ h := by
  constructor
  · intro p e
    have d := congrArg Edges.get (Value.graph.inj p)
    simp only [Edges.get_of] at d
    rw [← mem_canonicalize e g,← mem_canonicalize e h,d]
  · intro p
    have d := ext (ordered g) (ordered h) (by intro e; simpa using p e)
    rw [graph,graph,d]

inductive Canonical : Value → Prop
  | nil : Canonical .nil
  | atom (a) : Canonical (.atom a)
  | pair {x y} : Canonical x → Canonical y → Canonical (.pair x y)
  | graph {g : Graph Value} : Ordered g →
      (∀ e ∈ g, ∀ v, e.1 = some v ∨ e.2 = some v → Canonical v) →
      Canonical (.graph (Edges.of g))

def Valid (e : Edge) := ∀ v, e.1 = some v ∨ e.2 = some v → Canonical v

theorem canonical_graph {g : Graph Value} (h : ∀ e ∈ g, Valid e) :
    Canonical (graph g) :=
  .graph (ordered _) (fun e m => h e ((mem_canonicalize ..).mp m))

def Sub (σ : Assignment) (a b : Form) :=
  ∀ v, Canonical v → a.den σ v → b.den σ v

end ProofSTT.Foundation.Static.Relation
