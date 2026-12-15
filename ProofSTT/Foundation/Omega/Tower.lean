import ProofSTT.Foundation.Omega.Derived

/-!
A rank is itself a value of the algebra. Every specialized universe
rule first demands a proof that the supplied expression is a single
numeral. No numeric level is inferred from arbitrary syntax.
-/
namespace ProofSTT.Foundation.Omega.Check
open Term Ty

def succ (j : Term) := Term.prod truth j

theorem at_number {ρ j} (u : holds ρ (typed j numbers)) :
    ∃ i, eval ρ j = one (num i) := by
  obtain ⟨z,k,h⟩ := (holds_typed ..).mp u
  obtain ⟨i,rfl⟩ := (eval_numbers ..).mp h
  exact ⟨i,k⟩

theorem rank_exists {ρ j} (u : holds ρ (typed j numbers)) :
    ∃ i, eval ρ (rankAt j) = carrier i := by
  obtain ⟨i,k⟩ := at_number u; exact ⟨_,rank_eq k⟩

theorem succ_one {ρ j i} (k : eval ρ j = one (num i)) :
    eval ρ (succ j) = one (num (i+1)) := by
  rw [succ,eval_prod,eval_truth,k,product_one]; rfl

theorem tower {ρ j i} (k : eval ρ j = one (num i)) :
    eval ρ (rankAt (succ j)) = eval ρ (next (rankAt j)) :=
  (rank_eq (succ_one k)).trans (next_level (rank_eq k)).symm

inductive Universe where
  | successor
  | stepUp
  | region
  | codes
  | boxed (x : Term)
  | openBox (x : Term)
  | closeBox (x : Term)
  | lower (x : Term)
  | distinct
  | boundedSigma (domain family : Term)
  | boundedPi (domain family : Term)
  deriving Repr

namespace Universe

def claim (j : Term) (r : Universe) : Term :=
  let d := rankAt j
  match r with
  | .successor => typed (succ j) numbers
  | .stepUp => eqv (rankAt (succ j)) (next d)
  | .region => inc d homogeneous
  | .codes => typed (boxIn (next d) (universeAt d)) (universeAt (rankAt (succ j)))
  | .boxed x => typed (boxIn d x) (universeAt d)
  | .openBox x => eqv (decode (boxIn d x)) (.meet d x)
  | .closeBox x => eqv (boxIn d (decode x)) x
  | .lower x => eqv (decode (raise d x)) (.meet d x)
  | .distinct => inc (universeAt d) (.neg (universeAt (rankAt (succ j))))
  | .boundedSigma a b => inc (sigma d a b) d
  | .boundedPi a b => inc (piSpace d a b) (rankAt (succ j))

def premise (j : Term) (r : Universe) : List Term :=
  match r with
  | .closeBox x => [typed x (universeAt (rankAt j))]
  | _ => []

def step (j : Term) (r : Universe) (g : Goal) : Option (List Goal) :=
  if g.lhs = truth ∧ g.rhs = r.claim j then
    some ((typed j numbers :: r.premise j).map fun p => ⟨g.depth,g.ctx,truth,p⟩)
  else none

theorem valid (ρ j) (r : Universe) (u : holds ρ (typed j numbers))
    (p : ∀ t ∈ r.premise j, holds ρ t) : holds ρ (r.claim j) := by
  obtain ⟨i,k⟩ := at_number u
  have h := rank_eq k
  have l := rank_eq (succ_one k)
  cases r <;> simp only [claim]
  case successor =>
    exact (holds_typed ..).mpr ⟨_,succ_one k,(eval_numbers ..).mpr ⟨i+1,rfl⟩⟩
  case stepUp => exact (holds_eqv ..).mpr (tower k)
  case region =>
    rw [holds_inc,h]; exact fun v m => (homogeneous_iff ..).mpr ⟨_,m⟩
  case codes =>
    rw [holds_typed,eval_boxIn (next_level h)]
    exact ⟨_,rfl,(universe_iff l _).mpr ⟨_,rfl⟩⟩
  case boxed x =>
    rw [holds_typed,eval_boxIn h]
    exact ⟨_,rfl,(universe_iff h _).mpr ⟨_,rfl⟩⟩
  case openBox x => exact (holds_eqv ..).mpr (unbox h _)
  case closeBox x => exact (holds_eqv ..).mpr (rebox h (p _ (List.mem_singleton_self _)))
  case lower x => exact (holds_eqv ..).mpr (unraise h _)
  case distinct =>
    exact (holds_inc ..).mpr fun _ m v => Nat.ne_of_lt (Nat.lt_succ_self i) (disjoint h l m v)
  case boundedSigma =>
    rw [holds_inc,h]; exact sigma_level h _ _
  case boundedPi =>
    rw [holds_inc,l]; exact pi_level h _ _

theorem sound (j : Term) (r : Universe) (g : Goal) (h : Solved (r.step j g)) : g.Valid := by
  obtain ⟨n,Γ,a,b⟩ := g
  simp only [step] at h
  split at h <;> try contradiction
  obtain ⟨rfl,rfl⟩ := ‹a = _ ∧ b = _›
  intro ρ e
  have facts (t) (k : t ∈ typed j numbers :: r.premise j) : holds ρ t :=
    Goal.fact (h _ (List.mem_map_of_mem k)) e
  exact prove (valid _ _ _ (facts _ (by simp)) (fun t m => facts t (.tail _ m)))

end Universe
end ProofSTT.Foundation.Omega.Check
