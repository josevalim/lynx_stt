import ProofSTT.Algebra.Static.Coding

/-!
The operational semantics gives even an unguarded body a meaning by
performing exactly rank(v)+1 approximants. Computing ranks within the
algebra lets the interpreter cover these inputs too.
-/
namespace ProofSTT.Algebra.Static.Coding
open Ty

abbrev next (x : Val) := cell .nil x
abbrev row (D : SetV) (x : Val) : SetV := fun y => D (cell x y)

def plus (a b c : Val) :=
  ∀ S : SetV, row S .nil b → (∀ i j, row S i j → row S (next i) (next j)) → row S a c

@[simp] theorem num_eq {n m} : T.encode n = T.encode m ↔ n = m :=
  ⟨Vector.injective,congrArg _⟩

theorem plus_iff (a b : Nat) (c : Val) :
    plus (T.encode a) (T.encode b) c ↔ c = T.encode (a+b) := by
  constructor
  · intro h
    let S : SetV := fun v => ∃ n, v = cell (T.encode n) (T.encode (n+b))
    have step {i j} (m : row S i j) : row S (next i) (next j) := by
      obtain ⟨n,e⟩ := m
      obtain ⟨rfl,rfl⟩ := Val.cons.inj e
      exact ⟨n+1,by rw [Nat.succ_add]; rfl⟩
    obtain ⟨n,k⟩ := h S ⟨0,by rw [Nat.zero_add]; rfl⟩ (fun _ _ => step)
    obtain ⟨p,q⟩ := Val.cons.inj k
    exact Vector.injective p ▸ q
  · rintro rfl S base step
    induction a with
    | zero => rw [Nat.zero_add]; exact base
    | succ a i => rw [Nat.succ_add]; exact step _ _ i

def Weights (V P G : SetV) :=
  row V .nil (next .nil) ∧ row V (.atom "observer") (next .nil) ∧
  (∀ a, (∃ n, a = T.encode n) → row V (tag "atom" a) (next .nil)) ∧
  (∀ a b m n k, row V a m → row V b n → plus m n k → row V (node "pair" a b) (next k)) ∧
  (∀ g n, row G g n → row V (tag "graph" g) (next n)) ∧
  row P .nil (next .nil) ∧ (∀ a n, row V a n → row P (next a) (next n)) ∧
  row G .nil (next .nil) ∧
  (∀ i o g u v n k l, row P i u → row P o v → row G g n → plus u v k → plus k n l →
    row G (more i o g) (next l))

def weight (x n : Val) := ∀ V P G, Weights V P G → row V x n

variable {V P G : SetV}

private theorem sums (a b : Nat) : plus (T.encode a) (T.encode b) (T.encode (a+b)) :=
  (plus_iff ..).mpr rfl

mutual
  theorem weight_value (h : Weights V P G) (v : Value) :
      row V (value v) (T.encode (rank v)) := by
    obtain ⟨hn,ho,ha,hp,hg,_⟩ := id h
    cases v with
    | nil => exact hn
    | observer => exact ho
    | atom a => exact ha _ ⟨_,rfl⟩
    | graph g =>
      rw [rank,Nat.add_comm]
      exact hg _ _ (weight_edges h g)
    | pair x y =>
      rw [rank, Nat.add_assoc, Nat.add_comm 1]
      exact hp _ _ _ _ _ (weight_value h x) (weight_value h y) (sums _ _)
  theorem weight_point (h : Weights V P G) (p : Endpt) :
      row P (point p) (T.encode (pointRank p)) := by
    obtain ⟨_,_,_,_,_,base,add,_⟩ := id h
    cases p with
    | marker => exact base
    | val v =>
      rw [pointRank,Nat.add_comm]
      exact add _ _ (weight_value h v)
  theorem weight_edges (h : Weights V P G) (g : Edges) :
      row G (edges g) (T.encode (edgeRank g)) := by
    obtain ⟨_,_,_,_,_,_,_,base,add⟩ := id h
    cases g with
    | nil => exact base
    | add i o g =>
      have k := add _ _ _ _ _ _ _ _ (weight_point h i) (weight_point h o) (weight_edges h g)
        (sums _ _) (sums _ _)
      rw [edgeRank,show 1 + pointRank i + pointRank o + edgeRank g =
          (pointRank i + pointRank o + edgeRank g)+1 from by omega]
      exact k
end

private def pairsOf {α : Type} (f : α → Val) (r : α → Nat) : SetV :=
  fun x => ∃ a, x = cell (f a) (T.encode (r a))

private theorem tuples {α : Type} (f : α → Val) (r : α → Nat) (x n : Val) :
    row (pairsOf f r) x n ↔ ∃ a, x = f a ∧ n = T.encode (r a) := by
  simp [row,pairsOf,cell]

theorem actual : Weights (pairsOf value rank) (pairsOf point pointRank) (pairsOf edges edgeRank) := by
  simp only [Weights,tuples]
  refine ⟨⟨.nil,rfl,rfl⟩,⟨.observer,rfl,rfl⟩,?_,?_,?_,⟨.marker,rfl,rfl⟩,?_,⟨.nil,rfl,rfl⟩,?_⟩
  · rintro _ ⟨n,rfl⟩
    obtain ⟨s,rfl⟩ := Upper.string_onto n
    exact ⟨.atom s,rfl,rfl⟩
  · rintro _ _ _ _ k ⟨x,rfl,rfl⟩ ⟨y,rfl,rfl⟩ p
    obtain rfl := (plus_iff ..).mp p
    exact ⟨.pair x y,rfl,by rw [rank,Nat.add_assoc,Nat.add_comm 1]; rfl⟩
  · rintro _ _ ⟨g,rfl,rfl⟩
    exact ⟨.graph g,rfl,by rw [rank,Nat.add_comm]; rfl⟩
  · rintro _ _ ⟨x,rfl,rfl⟩
    exact ⟨.val x,rfl,by rw [pointRank,Nat.add_comm]; rfl⟩
  · rintro _ _ _ _ _ _ k l ⟨i,rfl,rfl⟩ ⟨o,rfl,rfl⟩ ⟨g,rfl,rfl⟩ p q
    obtain rfl := (plus_iff ..).mp p
    obtain rfl := (plus_iff ..).mp q
    refine ⟨.add i o g,rfl,?_⟩
    rw [edgeRank,show 1 + pointRank i + pointRank o + edgeRank g =
      (pointRank i + pointRank o + edgeRank g)+1 from by omega]
    rfl

theorem weight_iff (x : Value) (n) : weight (value x) n ↔ n = T.encode (rank x) := by
  constructor
  · intro h
    obtain ⟨y,e,p⟩ := (tuples ..).mp (h _ _ _ actual)
    exact value_inj e ▸ p
  · rintro rfl _ _ _ h
    exact weight_value h x

end ProofSTT.Algebra.Static.Coding
