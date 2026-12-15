import ProofSTT.Foundation.Trace
import ProofSTT.Foundation.Recursive
import ProofSTT.Algebra.Static.Conservative

/-!
Preservation for Duboc's closed finite fragment with arbitrary nesting
of Booleans, products and ordinary arrows. Approximation depends on the
*finite list of tests*, even at an endpoint that is itself a closure.
The proof never assumes a global graph for a function.
-/
namespace ProofSTT.Foundation.Static
open Ty Algebra.Static

/-- Raw traversal. Use a fragment check before treating it as a translation.
Both supported forms of recursion target the derived least fixed point. -/
def convert : Form → T
  | .nil => .nil
  | .atom a => .atom a
  | .var i => .var i
  | .all b => .all (convert b)
  | .join a b => .join (convert a) (convert b)
  | .meet a b => .meet (convert a) (convert b)
  | .neg a => .neg (convert a)
  | .prod a b => .prod (convert a) (convert b)
  | .arr a b => .arr (convert a) (convert b)
  | .least b | .guarded b => (convert b).mu
  | .bot | .observer => .bot

def shared : Form → Bool
  | .nil | .atom _ | .var _ | .bot => true
  | .join a b | .meet a b | .prod a b | .arr a b => shared a && shared b
  | .neg a | .all a => shared a
  | _ => false

def quantified (t : Form) := if shared t then some (convert t) else none

def compile (t : Form) := if t.ordinary then some (convert t) else none

def runtime (t : Form) (_ : t.ordinary) := convert t

theorem compile_iff (t : Form) (u : T) : compile t = some u ↔ ∃ h, runtime t h = u := by
  by_cases h : t.ordinary <;> simp [h,compile,runtime]

theorem closed (t : Form) (h : t.ordinary) : (runtime t h).scopedAt 0 := by
  unfold runtime
  induction t <;> simp only [Form.ordinary,Bool.and_eq_true] at h <;> try contradiction
  all_goals simp only [convert,T.scopedAt,Bool.and_eq_true]
  all_goals first | rfl | (try constructor) <;> solve_by_elim [And.left, And.right]

def edges (f : Val → Value) (g : Graph Val) : Value :=
  .graph (.of (g.map fun (i,o) => (i.map f,o.map f)))

private def changePoint (gs : Val → Graph Val) (f : Val → Value) : Val → Value
  | .cons x y => .pair (f x) (f y)
  | .atom a => .atom a
  | .nil => .nil
  | v => edges f (gs v)

theorem matching_edges {f : Val → Value} {A B : VTy} {C D : SetD}
    (l : ∀ x, A x ↔ C (f x)) (r : ∀ x, B x ↔ D (f x)) (g : Graph Val) :
    Graph.arrow A B g ↔ arrow C D (edges f g) := by
  have i (x : Option Val) : Graph.accepts A x ↔ Graph.accepts C (x.map f) := by
    cases x <;> first | rfl | exact l _
  have o (y : Option Val) : Graph.returns B y ↔ Graph.returns D (y.map f) := by
    cases y <;> first | rfl | exact r _
  simp only [edges,arrow,Edges.get_of]
  constructor
  · intro h x y m
    obtain ⟨⟨a,b⟩,s,t⟩ := List.mem_map.mp m
    cases t
    exact fun p => (o b).mp (h a b s ((i a).mpr p))
  · intro h x y m p
    exact (o y).mpr (h _ _ (List.mem_map_of_mem m) ((i x).mp p))

private def agrees (ρ : Model) (σ : Assignment) (x : Val) (y : Value) (t : Form) :=
  (convert t).den ρ x ↔ t.den σ y

private def tests (ts : List Form) (ρ : Model) : Trace.Tests :=
  ts.flatMap fun t => match t with
    | .arr a b => [((convert a).den ρ,(convert b).den ρ)]
    | _ => []

theorem choose_samples (ts : List Form) (ρ : Model) :
    ∃ gs : Val → Graph Val, ∀ f, callable f → ∀ a b, Form.arr a b ∈ ts →
      (ordinary ((convert a).den ρ) ((convert b).den ρ) f ↔
       Graph.arrow ((convert a).den ρ) ((convert b).den ρ) (gs f)) := by
  apply Classical.axiomOfChoice (r := fun (f : Val) (g : Graph Val) =>
    callable f → ∀ a b, Form.arr a b ∈ ts →
      (ordinary ((convert a).den ρ) ((convert b).den ρ) f ↔
       Graph.arrow ((convert a).den ρ) ((convert b).den ρ) g))
  intro f
  by_cases h : callable f
  · obtain ⟨g,_,_,k⟩ := Trace.finite h (tests ts ρ)
    refine ⟨g,fun _ a b m => k _ _ ?_⟩
    exact List.mem_flatMap.mpr ⟨.arr a b,m,List.mem_singleton_self _⟩
  · exact ⟨[],fun p => (h p).elim⟩

private theorem preserve (ρ : Model) (σ : Assignment) (gs : Val → Graph Val)
    (f : Val → Value) (v : Val) (t : Form)
    (h : t.ordinary)
    (sample : callable v → ∀ a b, Form.arr a b ∈ t.tests →
      (ordinary ((convert a).den ρ) ((convert b).den ρ) v ↔
       Graph.arrow ((convert a).den ρ) ((convert b).den ρ) (gs v)))
    (sm : ∀ u ∈ t.subtests, ∀ x, agrees ρ σ x (f x) u) :
    agrees ρ σ v (changePoint gs f v) t := by
  induction t with
  | bot => rfl
  | observer | var | all | least | guarded => contradiction
  | nil | atom =>
    cases v <;> simp [agrees,convert,T.nil,T.atom,T.den,Form.den,Form.eval,one,changePoint,edges]
  | join a b i j | meet a b i j =>
    simp only [Form.ordinary,Bool.and_eq_true] at h
    have l := i h.1 (fun c a b m => sample c a b (List.mem_append.mpr (.inl m)))
      (fun u m => sm u (List.mem_append.mpr (.inl m)))
    have r := j h.2 (fun c a b m => sample c a b (List.mem_append.mpr (.inr m)))
      (fun u m => sm u (List.mem_append.mpr (.inr m)))
    first | exact or_congr l r | exact and_congr l r
  | neg a i => exact not_congr (i h sample sm)
  | prod a b _ _ =>
    cases v with
    | cons x y => exact and_congr (sm a (.head _) x) (sm b (.tail _ (.head _)) y)
    | _ => rfl
  | arr a b _ _ =>
    have e (k : callable v) := (sample k a b (.head _)).trans
      (matching_edges (sm a (.head _)) (sm b (.tail _ (.head _))) (gs v))
    cases v with
    | closure | recList => exact e trivial
    | _ => exact ⟨fun h => h.1,fun h => False.elim h⟩

private theorem simulate (ρ : Model) (σ : Assignment) (ts : List Form) (n : Nat)
    (h : ∀ t ∈ ts, t.ordinary ∧ t.depth ≤ n) :
    ∃ f : Val → Value, ∀ t ∈ ts, ∀ x, agrees ρ σ x (f x) t := by
  induction n generalizing ts with
  | zero =>
    exact ⟨fun _ => .nil,fun t m => False.elim
      (Nat.lt_irrefl _ (Form.enough t (h t m).1 (h t m).2).1)⟩
  | succ n ih =>
    obtain ⟨f,w⟩ := ih (ts.flatMap Form.subtests) (by
      intro u m
      obtain ⟨t,mt,mu⟩ := List.mem_flatMap.mp m
      obtain ⟨a,b⟩ := (Form.enough t (h t mt).1 (h t mt).2).2 u mu
      exact ⟨a,Nat.le_of_lt_succ b⟩)
    obtain ⟨g,hg⟩ := choose_samples (ts.flatMap Form.tests) ρ
    exact ⟨changePoint g f,fun t m x => preserve ρ σ g f x t (h t m).1
      (fun c a b v => hg x c a b (List.mem_flatMap.mpr ⟨t,m,v⟩))
      (fun u v => w u (List.mem_flatMap.mpr ⟨t,m,v⟩))⟩

theorem transfer (ρ : Model) (σ : Assignment) {a b : Form}
    (ha : a.ordinary) (hb : b.ordinary) (h : a.den σ ⊑ b.den σ) :
    (runtime a ha).den ρ ⊑ (runtime b hb).den ρ := by
  obtain ⟨f,u⟩ := simulate ρ σ [a,b] (max a.depth b.depth) (by
    intro t m
    simp at m
    rcases m with rfl | rfl
    · exact ⟨ha,Nat.le_max_left _ _⟩
    · exact ⟨hb,Nat.le_max_right _ _⟩)
  exact fun v m => (u b (.tail _ (.head _)) v).mpr (h _ ((u a (.head _) v).mp m))

theorem compile_sound (ρ : Model) (σ : Assignment) {a b : Form} {x y : T}
    (hx : compile a = some x) (hy : compile b = some y) (h : a.den σ ⊑ b.den σ) :
    x.den ρ ⊑ y.den ρ := by
  obtain ⟨p,rfl⟩ := (compile_iff ..).mp hx
  obtain ⟨q,rfl⟩ := (compile_iff ..).mp hy
  exact transfer ρ σ p q h

end ProofSTT.Foundation.Static
