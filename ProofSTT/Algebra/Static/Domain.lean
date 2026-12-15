import ProofSTT.Algebra.Syntax

/-!
The constants, products and unary finite relations of the static domain
in Duboc, chapter 3. The two markers are only allowed at the endpoints of
edges. Lists present finite relations, so the arrow test is insensitive
to permutations and repetitions. A free set variable can distinguish
different presentations. A separate constant observer is inert here. The locality results allow even this extra power.
-/
namespace ProofSTT.Algebra.Static
open Ty

mutual
  inductive Value where
    | nil
    | observer
    | atom (name : String)
    | pair (x y : Value)
    | graph (g : Edges)
    deriving Repr, DecidableEq

  inductive Endpt where
    | marker
    | val (x : Value)
    deriving Repr, DecidableEq

  inductive Edges where
    | nil
    | add (i o : Endpt) (rest : Edges)
    deriving Repr, DecidableEq
end

abbrev SetD := Ty Value
abbrev Assignment := Nat → SetD

def Endpt.get : Endpt → Option Value
  | .marker => none
  | .val x => some x

def Endpt.of : Option Value → Endpt
  | none => .marker
  | some x => .val x

def Edges.get : Edges → Graph Value
  | .nil => []
  | .add i o g => (i.get,o.get)::g.get

def Edges.of : Graph Value → Edges
  | [] => .nil
  | (i,o)::g => .add (.of i) (.of o) (of g)

@[simp] theorem Edges.get_of (g : Graph Value) : (Edges.of g).get = g := by
  induction g with
  | nil => rfl
  | cons p g ih =>
    obtain ⟨i,o⟩ := p
    cases i <;> cases o <;> simp [get,of,ih,Endpt.get,Endpt.of]

def product (A B : SetD) : SetD
  | .pair x y => A x ∧ B y
  | _ => False

def arrow (A B : SetD) : SetD
  | .graph g => Graph.arrow A B g.get
  | _ => False

theorem arrow_sub {A B C D : SetD} :
    arrow A B ⊑ arrow C D ↔ C ⊑ A ∧ B ⊑ D := by
  rw [← Graph.arrow_sub]
  constructor
  · intro h g
    have m : Graph.arrow A B (Edges.of g).get → Graph.arrow C D (Edges.of g).get :=
      h (.graph (.of g))
    simpa only [Edges.get_of] using m
  · intro h d hd
    cases d <;> try contradiction
    exact h _ hd

def Endpt.values : Endpt → List Value
  | .marker => []
  | .val x => [x]

def Edges.values : Edges → List Value
  | .nil => []
  | .add i o g => i.values ++ o.values ++ g.values

def children : Value → List Value
  | .pair x y => [x,y]
  | .graph g => g.values
  | _ => []

mutual
  @[simp] def rank : Value → Nat
    | .nil | .observer | .atom _ => 1
    | .pair x y => 1 + rank x + rank y
    | .graph g => 1 + edgeRank g

  @[simp] def pointRank : Endpt → Nat
    | .marker => 1
    | .val x => 1 + rank x

  @[simp] def edgeRank : Edges → Nat
    | .nil => 1
    | .add i o g => 1 + pointRank i + pointRank o + edgeRank g
end

theorem Endpt.smaller {x : Value} {e : Endpt} (m : x ∈ e.values) : rank x < pointRank e := by
  cases e <;> simp [values] at m
  subst x
  simp

theorem Edges.smaller {x : Value} {g : Edges} (m : x ∈ g.values) : rank x < edgeRank g := by
  cases g with
  | nil => contradiction
  | add i o g =>
    simp only [values,List.mem_append] at m
    simp only [edgeRank]
    rcases m with (p|p)|p
    · have h := Endpt.smaller p
      omega
    · have h := Endpt.smaller p
      omega
    · have h := Edges.smaller p
      omega

theorem smaller {x y : Value} (m : x ∈ children y) : rank x < rank y := by
  cases y with
  | pair a b =>
    simp [children] at m
    rcases m with rfl | rfl <;> simp <;> omega
  | graph g =>
    have h := Edges.smaller (g := g) m
    simp
    omega
  | _ => contradiction

def hull : Nat → Value → List Value
  | 0, v => [v]
  | n+1, v => v :: (children v).flatMap (hull n)

/-- A repeated subvalue has a single membership bit, even when it
appears in many branches. Remove duplicates before enumerating subsets. -/
def support (v : Value) := (hull (rank v) v).eraseDups

theorem mem_support {x v} : x ∈ support v ↔ x ∈ hull (rank v) v :=
  List.mem_eraseDups
def Closed (s : List Value) := ∀ v ∈ s, ∀ x ∈ children v, x ∈ s

theorem mem_hull (n : Nat) (v : Value) : v ∈ hull n v := by
  cases n <;> simp [hull]

theorem member (v : Value) : v ∈ support v := mem_support.mpr (mem_hull _ v)

theorem closed_hull (n : Nat) (v : Value) (h : rank v ≤ n) : Closed (hull n v) := by
  induction n generalizing v with
  | zero =>
    intro d m x e
    simp [hull] at m
    subst d
    have p := smaller e
    omega
  | succ n ih =>
    intro d m x e
    simp only [hull,List.mem_cons,List.mem_flatMap] at m ⊢
    right
    rcases m with rfl | ⟨u,hu,hv⟩
    · exact ⟨x,e,mem_hull ..⟩
    · have p := smaller hu
      exact ⟨u,hu,ih u (by omega) d hv x e⟩

theorem closed (v : Value) : Closed (support v) := by
  intro x m y k
  exact mem_support.mpr (closed_hull _ v (Nat.le_refl _) x (mem_support.mp m) y k)

/-- Every value has a finite set of subvalues. The domain is infinite. -/
theorem fresh (s : List Value) : ∃ v, v ∉ s := by
  have large (n : Nat) : ∃ v : Value, n < rank v := by
    induction n with
    | zero => exact ⟨.nil,by decide⟩
    | succ n ih =>
      obtain ⟨v,h⟩ := ih
      exact ⟨.pair .nil v,by simp; omega⟩
  have bound (v : Value) (l : List Value) (h : v ∈ l) : rank v ≤ (l.map rank).sum := by
    induction l with
    | nil => contradiction
    | cons x l ih =>
      simp only [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp h with rfl | k
      · omega
      · exact Nat.le_trans (ih k) (Nat.le_add_left _ _)
  obtain ⟨v,h⟩ := large (s.map rank).sum
  exact ⟨v,fun m => Nat.not_le_of_lt h (bound _ _ m)⟩

end ProofSTT.Algebra.Static
