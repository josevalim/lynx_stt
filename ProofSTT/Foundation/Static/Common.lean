import ProofSTT.Foundation.Static.Tests

/-!
Sharp criterion *for the list presentation*. The padding proof uses
different lists of edges representing the same relation as distinct
points of the carrier. Individual arrow tests ignore repetition, but a
bound set variable can distinguish the presentations. No quotient by
extensional equality of graphs is assumed in this theorem.
-/
namespace ProofSTT.Foundation.Static
open Ty Algebra.Static

theorem embed_injective {g : Callable → Leaf} (h : Function.Injective g)
    {x y : Val} (e : embed g x = embed g y) : x = y := by
  have inv (x : Val) (y : Callable) (e : embed g x = (g y).val) : x = y.val := by
    have k (x : Callable) (u : (g x).val = (g y).val) : x.val = y.val :=
      congrArg Subtype.val (h (Subtype.ext u))
    have leaf := (g y).property
    rw [← e] at leaf
    cases x with
    | closure a b => exact k ⟨.closure a b,trivial⟩ e
    | recList a b c => exact k ⟨.recList a b c,trivial⟩ e
    | _ => contradiction
  cases y with
  | closure a b => exact inv x ⟨.closure a b,trivial⟩ e
  | recList a b c => exact inv x ⟨.recList a b c,trivial⟩ e
  | _ =>
    cases x with
    | closure a b => exact (inv _ ⟨.closure a b,trivial⟩ e.symm).symm
    | recList a b c => exact (inv _ ⟨.recList a b c,trivial⟩ e.symm).symm
    | _ =>
      simp only [embed,Value.pair.injEq,Value.atom.injEq] at e
      first
      | contradiction
      | rfl
      | exact congrArg Val.atom e
      | exact congr (congrArg Val.cons (embed_injective h e.1)) (embed_injective h e.2)
termination_by structural x

namespace Tests

def padding (e : Edge) (g : Graph Value) (x : Val) : Graph Value :=
  let n := g.length + Algebra.Upper.value x
  g ++ List.replicate (n*n) e

theorem length (e : Edge) (g : Graph Value) (x : Val) :
    (padding e g x).length = Algebra.Upper.pack g.length (Algebra.Upper.value x) := by
  simp [padding,Algebra.Upper.pack,Nat.add_comm]

theorem padded {A B : SetD} {e : Edge} (ok : Graph.accepts A e.1 → Graph.returns B e.2)
    (g : Graph Value) (x : Val) : Graph.arrow A B (padding e g x) ↔ Graph.arrow A B g := by
  constructor
  · exact fun h i o m => h i o (List.mem_append_left _ m)
  · intro h i o m
    rcases List.mem_append.mp m with u|u
    · exact h i o u
    · have k := (List.mem_replicate.mp u).2
      subst e
      exact ok

def getEdges : Value → Graph Value
  | .graph g => g.get
  | _ => []

def mark (e : Edge) (f : Val → Value) (x : Callable) : Leaf :=
  ⟨.graph (.of (padding e (getEdges (f x.val)) x.val)),trivial⟩

theorem mark_injective (e : Edge) (f : Val → Value) : Function.Injective (mark e f) := by
  intro x y h
  have k := congrArg (fun z : Leaf => (getEdges z.val).length) h
  simp only [mark,getEdges,Edges.get_of,length,Algebra.Upper.pack_eq,
    Algebra.Upper.value_eq] at k
  exact Subtype.ext k.2

def funTest := Form.arr .bot (.neg .bot)

theorem depth_bound (ts : List Form) (u : Form) (m : u ∈ ts) :
    depth u < (ts.map depth).sum + 1 := by
  induction ts with
  | nil => contradiction
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp m with rfl|e
    · omega
    · have k := ih e; omega

private theorem agrees {ts : List Test} {e} (h : allows ts e) :
    ∃ g : Callable → Leaf, Function.Injective g ∧ ∀ t ∈ ts, AgreesAt (embed g) t.form := by
  let us := funTest :: ts.map Test.form
  obtain ⟨f,w⟩ := simulate_regular us ((us.map depth).sum+1) (by
    intro t m
    refine ⟨?_,depth_bound us t m⟩
    rcases List.mem_cons.mp m with rfl|z
    · rfl
    · obtain ⟨r,_,rfl⟩ := List.mem_map.mp z
      exact r.ok)
  refine ⟨mark e f,mark_injective ..,?_⟩
  intro t m ρ σ x
  have k := w t.form (List.mem_cons_of_mem _ (List.mem_map_of_mem m)) ρ σ x
  by_cases c : callable x
  · have callable_test : (convert funTest).den ρ x := ⟨c,fun _ l => False.elim l⟩
    have v := (w funTest (.head _) ρ σ x).mp callable_test
    have id : embed (mark e f) x = (mark e f ⟨x,c⟩).val := by cases x <;> first | contradiction | rfl
    rw [k,id]
    unfold mark
    cases d : f x with
    | graph g =>
      change Graph.arrow _ _ g.get ↔ Graph.arrow _ _ (Edges.of (padding e g.get x)).get
      rw [Edges.get_of, padded (h t m σ)]
    | _ => rw [d] at v; contradiction
  · cases x with
    | nil | atom | cons => exact ⟨fun u => u.1,fun u => False.elim u⟩
    | _ => exact False.elim (c trivial)

theorem sufficient (ts : List Test) (ρ : Model) (σ : Assignment) (ok : common ts) :
    preservesAll ts ρ σ := by
  obtain ⟨_,u⟩ := ok
  obtain ⟨g,i,k⟩ := agrees u
  have m (a) (h : within ts a) (x) : (convert a).den ρ x ↔ a.den σ (embed g x) := by
    refine preserves h.1 (by intro j l; omega) (fun _ => @embed_injective g i) ?_ x
    intro b c l
    obtain ⟨t,z,w⟩ := List.mem_map.mp (h.2 _ l)
    rw [← w]
    exact k t z
  intro a b ha hb sub x p
  exact (m b hb x).mpr (sub _ ((m a ha x).mp p))

theorem criterion (ts : List Test) (ρ : Model) (σ : Assignment) :
    preservesAll ts ρ σ ↔ common ts := ⟨necessary,sufficient ts ρ σ⟩

end Tests
end ProofSTT.Foundation.Static
