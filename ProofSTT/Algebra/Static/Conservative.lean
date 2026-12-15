import ProofSTT.Algebra.Static.Separation

/-!
Conservativity for closed finite types without quantification or recursion.
Given a finite family of tests, replace each use of the identity observation
by one finite graph that preserves all the tests simultaneously. Membership
at individual values may change. The existence of a counterexample to an
inclusion does not change.
-/
namespace ProofSTT.Algebra.Static
open Ty

namespace Form

def ordinary : Form → Bool
  | .bot | .nil | .atom _ => true
  | .join a b | .meet a b | .prod a b | .arr a b => a.ordinary && b.ordinary
  | .neg a => a.ordinary
  | _ => false

def depth : Form → Nat
  | .join a b | .meet a b => max a.depth b.depth
  | .prod a b | .arr a b => max a.depth b.depth + 1
  | .neg a => a.depth
  | _ => 1

/-- Decompose only the Boolean connectives at the current value. -/
def tests : Form → List Form
  | .join a b | .meet a b => a.tests ++ b.tests
  | .neg a => a.tests
  | t => [t]

/-- The immediate tests of pair components and graph endpoints. -/
def subtests : Form → List Form
  | .join a b | .meet a b => a.subtests ++ b.subtests
  | .prod a b | .arr a b => [a,b]
  | .neg a => a.subtests
  | _ => []

theorem enough (t : Form) {n : Nat} (h : t.ordinary) (k : t.depth ≤ n) :
    0 < n ∧ ∀ u ∈ t.subtests, u.ordinary ∧ u.depth < n := by
  induction t with
  | neg a i => exact i h k
  | join a b i j | meet a b i j =>
    simp only [ordinary,Bool.and_eq_true] at h
    simp only [depth,Nat.max_le] at k
    obtain ⟨p,hp⟩ := i h.1 k.1
    obtain ⟨_,hq⟩ := j h.2 k.2
    exact ⟨p,fun u m => (List.mem_append.mp m).elim (hp u) (hq u)⟩
  | prod a b _ _ | arr a b _ _ =>
    simp only [ordinary,Bool.and_eq_true] at h
    simp only [depth] at k
    refine ⟨by omega,?_⟩
    intro u m
    simp [subtests] at m
    rcases m with rfl|rfl
    · exact ⟨h.1,by omega⟩
    · exact ⟨h.2,by omega⟩
  | bot | nil | atom => exact ⟨k,by simp [subtests]⟩
  | observer | var | all | least | guarded => contradiction

end Form

namespace Observer

/-- A *single* finite sample suffices for any fixed finite list of
inclusion queries, even if some queries must fail. -/
theorem finite_sample (ρ : Assignment) (ts : List Form) :
    ∃ g, identitySample g ∧
      ∀ a b, Form.arr a b ∈ ts → (Graph.arrow (E a ρ) (E b ρ) g ↔ E a ρ ⊑ E b ρ) := by
  have build : ∃ g, identitySample g ∧
      ∀ a b, Form.arr a b ∈ ts → Graph.arrow (E a ρ) (E b ρ) g → E a ρ ⊑ E b ρ := by
    induction ts with
    | nil => exact ⟨[],by simp [identitySample],by simp⟩
    | cons t ts ih =>
      obtain ⟨g,u,k⟩ := ih
      by_cases existsBad : ∃ a b x, t = Form.arr a b ∧ E a ρ x ∧ ¬ E b ρ x
      · obtain ⟨a,b,x,rfl,ax,bx⟩ := existsBad
        refine ⟨(some x,some x)::g,?_,?_⟩
        · intro i o m
          rcases List.mem_cons.mp m with w|w
          · exact ⟨x,Prod.mk.inj w⟩
          · exact u _ _ w
        · intro c d m h
          rcases List.mem_cons.mp m with w|w
          · cases w
            exact (bx (h _ _ (.head _) ax)).elim
          · exact k c d w (fun i o r => h i o (.tail _ r))
      · refine ⟨g,u,?_⟩
        intro a b m h
        rcases List.mem_cons.mp m with w|w
        · intro x xh
          exact Classical.byContradiction fun n => existsBad ⟨a,b,x,w.symm,xh,n⟩
        · exact k a b w h
  obtain ⟨g,u,k⟩ := build
  exact ⟨g,u,fun a b m => ⟨k a b m,fun h => (all_samples ..).mp h _ u⟩⟩

private theorem fresh_atom (ts : List Form) : ∃ k, Form.atom k ∉ ts := by
  let width := fun t : Form => match t with | .atom s => s.length | _ => 0
  have bound (s : String) (l : List Form) (m : .atom s ∈ l) : s.length ≤ (l.map width).sum := by
    induction l with
    | nil => contradiction
    | cons t l ih =>
      simp only [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp m with rfl|k
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (ih k) (Nat.le_add_left _ _)
  let k := String.ofList (List.replicate ((ts.map width).sum+1) 'a')
  exact ⟨k,fun m => by have h := bound _ _ m; simp [k] at h; omega⟩

private def edges (f : Value → Value) (g : Graph Value) : Value :=
  .graph (.of (g.map fun (i,o) => (i.map f,o.map f)))

private def changePoint (source : Bool) (k : String) (g : Graph Value) (f : Value → Value) :
    Value → Value
  | .observer => if source then edges f g else .atom k
  | .pair x y => .pair (f x) (f y)
  | .graph r => edges f r.get
  | .atom a => .atom a
  | .nil => .nil

private def op (mode : Bool) := if mode then hybrid else arrow

private theorem matching_edges {f : Value → Value} {A B C D : SetD}
    (l : ∀ x, A x ↔ C (f x)) (r : ∀ x, B x ↔ D (f x)) (g : Graph Value) (mode : Bool) :
    Graph.arrow A B g ↔ op mode C D (edges f g) := by
  have i (x : Option Value) : Graph.accepts A x ↔ Graph.accepts C (x.map f) := by
    cases x <;> first | rfl | exact l _
  have o (y : Option Value) : Graph.returns B y ↔ Graph.returns D (y.map f) := by
    cases y <;> first | rfl | exact r _
  have e : op mode C D (edges f g) =
      Graph.arrow C D (g.map fun (i,o) => (i.map f,o.map f)) := by
    cases mode <;> simp [op,edges,hybrid,arrow]
  rw [e]
  constructor
  · intro h x y m
    obtain ⟨⟨a,b⟩,s,t⟩ := List.mem_map.mp m
    cases t
    exact fun p => (o b).mp (h a b s ((i a).mpr p))
  · intro h x y m p
    exact (o y).mpr (h _ _ (List.mem_map_of_mem m) ((i x).mp p))

private def agrees (src dst : Bool) (ρ σ : Assignment) (x y : Value) (t : Form) :=
  t.eval (op src) ρ x ↔ t.eval (op dst) σ y

private theorem preserve (src dst : Bool) (ρ σ : Assignment) (k : String)
    (g : Graph Value) (f : Value → Value) (v : Value) (t : Form)
    (h : t.ordinary) (fresh : Form.atom k ∉ t.tests)
    (sample : ∀ a b, Form.arr a b ∈ t.tests → (Graph.arrow (E a ρ) (E b ρ) g ↔ E a ρ ⊑ E b ρ))
    (sm : ∀ u ∈ t.subtests, ∀ x, agrees src dst ρ σ x (f x) u) :
    agrees src dst ρ σ v (changePoint src k g f v) t := by
  induction t with
  | bot => rfl
  | observer | var | all | least | guarded => contradiction
  | nil =>
    cases v <;> cases src <;> simp [agrees,Form.eval,one,changePoint,edges]
  | atom a =>
    simp [Form.tests] at fresh
    cases v <;> cases src <;> simp [agrees,Form.eval,one,changePoint,edges,fresh]
  | join a b i j | meet a b i j =>
    simp only [Form.ordinary,Bool.and_eq_true] at h
    have l := i h.1 (fun m => fresh (List.mem_append.mpr (.inl m)))
      (fun a b m => sample a b (List.mem_append.mpr (.inl m)))
      (fun u m => sm u (List.mem_append.mpr (.inl m)))
    have r := j h.2 (fun m => fresh (List.mem_append.mpr (.inr m)))
      (fun a b m => sample a b (List.mem_append.mpr (.inr m)))
      (fun u m => sm u (List.mem_append.mpr (.inr m)))
    first | exact or_congr l r | exact and_congr l r
  | neg a i => exact not_congr (i h fresh sample sm)
  | prod a b _ _ =>
    cases v with
    | pair x y => exact and_congr (sm a (.head _) x) (sm b (.tail _ (.head _)) y)
    | observer => cases src <;> rfl
    | _ => rfl
  | arr a b _ _ =>
    have e (r : Graph Value) := matching_edges (sm a (.head _)) (sm b (.tail _ (.head _))) r dst
    cases v with
    | graph r => cases src <;> exact e r.get
    | observer =>
      cases src with
      | false => cases dst <;> rfl
      | true => exact (sample a b (.head _)).symm.trans (e g)
    | _ => cases src <;> cases dst <;> rfl

private theorem simulate (src dst : Bool) (ρ σ : Assignment) (ts : List Form) (n : Nat)
    (h : ∀ t ∈ ts, t.ordinary ∧ t.depth ≤ n) :
    ∃ f : Value → Value, ∀ t ∈ ts, ∀ x, agrees src dst ρ σ x (f x) t := by
  induction n generalizing ts with
  | zero =>
    exact ⟨id,fun t m => False.elim
      (Nat.lt_irrefl _ (Form.enough t (h t m).1 (h t m).2).1)⟩
  | succ n ih =>
    obtain ⟨f,w⟩ := ih (ts.flatMap Form.subtests) (by
      intro u m
      obtain ⟨t,mt,mu⟩ := List.mem_flatMap.mp m
      obtain ⟨a,b⟩ := (Form.enough t (h t mt).1 (h t mt).2).2 u mu
      exact ⟨a,Nat.le_of_lt_succ b⟩)
    obtain ⟨k,hk⟩ := fresh_atom (ts.flatMap Form.tests)
    obtain ⟨g,_,hg⟩ := finite_sample ρ (ts.flatMap Form.tests)
    exact ⟨changePoint src k g f,fun t m x => preserve src dst ρ σ k g f x t (h t m).1
      (fun v => hk (List.mem_flatMap.mpr ⟨t,m,v⟩))
      (fun a b v => hg a b (List.mem_flatMap.mpr ⟨t,m,v⟩))
      (fun u v => w u (List.mem_flatMap.mpr ⟨t,m,v⟩))⟩

private theorem transfer (src dst : Bool) (ρ σ : Assignment) {a b : Form}
    (ha : a.ordinary) (hb : b.ordinary) (h : a.eval (op dst) σ ⊑ b.eval (op dst) σ) :
    a.eval (op src) ρ ⊑ b.eval (op src) ρ := by
  obtain ⟨f,u⟩ := simulate src dst ρ σ [a,b] (max a.depth b.depth) (by
    intro t m
    simp at m
    rcases m with rfl | rfl
    · exact ⟨ha,Nat.le_max_left _ _⟩
    · exact ⟨hb,Nat.le_max_right _ _⟩)
  exact fun v m => (u b (.tail _ (.head _)) v).mpr (h _ ((u a (.head _) v).mp m))

/-- All closed Boolean combinations of constants, products and arrows
retain exactly their subtyping judgments in the hybrid model. -/
theorem conservative {a b : Form} (ha : a.ordinary) (hb : b.ordinary) (ρ σ : Assignment) :
    a.den ρ ⊑ b.den ρ ↔ E a σ ⊑ E b σ :=
  ⟨transfer true false σ ρ ha hb,transfer false true ρ σ ha hb⟩

end Observer
end ProofSTT.Algebra.Static
