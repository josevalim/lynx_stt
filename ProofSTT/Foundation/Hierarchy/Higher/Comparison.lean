import ProofSTT.Foundation.Hierarchy.Higher.Upper.Membership
import ProofSTT.Foundation.Hierarchy.Higher.Correct
import ProofSTT.Foundation.Hierarchy.Truth.Numbers

/-!
Two explicit translations. Over the union of the finite ranks, closed
subtyping and full finite-type arithmetic have the same semantic truth
problems. The correspondence also holds for parameter-free definitions
of sets of natural numbers. Neither statement assumes a complete proof
calculus or a decision procedure.
-/
namespace ProofSTT.Foundation.Hierarchy.Higher.Reverse
open Ty Term

def query (i : Nat) (a b : Term) : Form [] .prop :=
  each i (.implies (member Names.none i (.var .here) a)
    (member Names.none i (.var .here) b))

theorem query_iff (i : Nat) (a b : Term) :
    (query i a b).value emptyEnv ↔ eval zero i a ⊑ eval zero i b := by
  rw [query,each_iff]
  apply forall_congr'
  intro x
  let ν : Values [shape i] := extendEnv emptyEnv (encode i x)
  have e : (Form.var .here).value ν = encode i x := rfl
  exact imp_congr (member_iff a (Assigns.empty _) e) (member_iff b (Assigns.empty _) e)

theorem upper {i : Nat} {a b : Term} (l : a.valid [] i) (r : b.valid [] i) :
    (query i a b).value emptyEnv ↔ ∀ ρ, eval ρ i a ⊑ eval ρ i b := by
  rw [query_iff]
  exact ⟨fun h ρ => by rw [Term.closed l ρ zero,Term.closed r ρ zero]; exact h,fun h => h zero⟩

theorem round_trip (p : Form [] .prop) :
    (query 0 truth p.statement).value emptyEnv ↔ p.value emptyEnv :=
  (upper rfl p.valid_statement).trans p.inclusion

theorem reflect_inclusion {i : Nat} {a b : Term} (l : a.valid [] i) (r : b.valid [] i) :
    (∀ ρ, eval ρ 0 truth ⊑ eval ρ 0 (query i a b).statement) ↔
      ∀ ρ, eval ρ i a ⊑ eval ρ i b :=
  (query i a b).inclusion.trans (upper l r)

abbrev Unary := Form [.num] .prop
def test (p : Unary) (n : Nat) := p.value (extendEnv (a := .num) emptyEnv n)

/-- Link a raw natural number to the arithmetic code of its unary numeral. -/
def predicate (a : Term) : Unary :=
  .existsAt .num (.conj
    (runtime (push (.var .here) (fun _ => .var (.next .here))) Truth.Numbers.isNumeral)
    (member Names.none 0 (.var .here) a))

theorem predicate_iff (a : Term) (n : Nat) :
    test (predicate a) n ↔ eval zero 0 a (Algebra.T.encode n) := by
  let ν : Values [.num] := extendEnv emptyEnv n
  let w := Truth.Numbers.valNum n
  have m (v : Nat) :
      (runtime (push (.var .here) (fun _ => .var (.next .here))) Truth.Numbers.isNumeral).value
        (extendEnv (a := .num) ν v) ↔ v = w := by
    rw [runtime_iff,Truth.Numbers.numeral_iff]; rfl
  have q : (member Names.none 0 (.var .here) a).value (extendEnv (a := .num) ν w) ↔
      eval zero 0 a (Algebra.T.encode n) :=
    member_iff _ (Assigns.empty _) rfl
  rw [test,predicate,Form.exists_iff]
  simp only [Form.conj_iff]
  constructor
  · rintro ⟨v,e,k⟩
    have d := (m v).mp e
    subst v; exact q.mp k
  · exact fun h => ⟨w,(m w).mpr rfl,q.mpr h⟩

def subset (p : Unary) := refineBy 0 numbers p.statement
theorem subset_valid (p : Unary) : (subset p).valid [] 0 :=
  Bool.and_eq_true_iff.mpr ⟨nats.valid,valid_select p.valid_statement (valid_here [] 0)⟩

theorem subset_iff (p : Unary) (n : Nat) :
    eval zero 0 (subset p) (Algebra.T.encode n) ↔ test p n := by
  rw [subset,eval_refine,and_iff_right (show eval zero 0 numbers (Algebra.T.encode n) from nats.mem zero n)]
  exact p.truth (Matches.extend (a := .num) (ν := emptyEnv) (ρ := zero) (Matches.empty zero) n)

theorem exact_finite_types (P : Ty Nat) :
    (∃ t : Term, t.valid [] 0 ∧ ∀ n, eval zero 0 t (Algebra.T.encode n) ↔ P n) ↔
      ∃ p : Unary, ∀ n, test p n ↔ P n := by
  constructor
  · rintro ⟨a,_,h⟩
    exact ⟨predicate a,fun n => (predicate_iff a n).trans (h n)⟩
  · rintro ⟨p,h⟩
    exact ⟨subset p,subset_valid p,fun n => (subset_iff p n).trans (h n)⟩

theorem beyond_second_order :
    ∃ p : Unary, ∀ q : Algebra.Arithmetic.Formula,
      ¬∀ n, test p n ↔ Truth.test q n := by
  refine ⟨predicate Truth.numeric,fun q h => Truth.beyond_second_order zero q ?_⟩
  intro n
  exact (predicate_iff ..).symm.trans (h n)

end ProofSTT.Foundation.Hierarchy.Higher.Reverse
