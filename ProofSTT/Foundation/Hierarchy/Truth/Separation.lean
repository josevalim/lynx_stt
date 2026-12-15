import ProofSTT.Foundation.Hierarchy.Truth.Interpreter
import ProofSTT.Foundation.Hierarchy.Truth.Serialization

/-!
Strict definability on natural numbers. The higher domain is used only
through one additional rank of quantification and boxing. No real, oracle,
set parameter or truth predicate appears as a constant of the expression.
-/
namespace ProofSTT.Foundation.Hierarchy.Truth
open Ty Term Serialization
open Algebra.Arithmetic (Formula)

def nums := Upper.erase Algebra.T.nat
theorem nums_closed : nums.scopedAt 0 := Upper.erase_scope (Algebra.T.scoped_nat 0)
theorem nums_minimal : nums.minimal := Upper.minimal (by decide)
theorem nums_den (ρ : Model) (v : Val) : nums.den ρ v ↔ ∃ n, v = Algebra.T.encode n := by
  rw [nums,T.den,Upper.erase_den _ _ (by decide),Algebra.T.nat_den]

/-- Position zero contains the sole argument. Extra free positions
default to zero and the empty set respectively. -/
def input : Algebra.Arithmetic.Subst := Algebra.push (.var 0) (fun _ => .nil)
theorem input_bare (i : Nat) : (input i).bare := by cases i <;> rfl
theorem input_scope (i : Nat) : (input i).scopedAt 1 := by cases i <;> rfl

def bodyOf (p : Formula) :=
  Upper.erase (p.compile input (fun _ => .bot))

def test (p : Formula) (n : Nat) := p.holds (Algebra.push n (fun _ => 0)) (fun _ => empty)

theorem body_iff (p : Formula) (ν : Model) (n : Nat) (w : Val) :
    (bodyOf p).den (push (one (Algebra.T.encode n)) ν) w ↔ test p n := by
  rw [bodyOf,T.den,Upper.erase_den _ _
    (p.bare (s := fun _ => .bot) input_bare (fun _ => rfl))]
  exact p.correct w (by intro i; cases i <;> rfl) (fun _ _ => Iff.rfl)

theorem body_closed (p : Formula) : (bodyOf p).scopedAt 1 :=
  Upper.erase_scope (p.scoped (s := fun _ => .bot) input_scope (fun _ => rfl))

theorem body_minimal (p : Formula) : (bodyOf p).minimal :=
  Upper.minimal (p.bare (s := fun _ => .bot) input_bare (fun _ => rfl))

def pull (p : Formula) := T.refinement .top
  (.iUnion nums (.meet (.inc (.prod (.var 1) (.var 0)) relation) (bodyOf p)))

theorem pull_closed (p : Formula) : (pull p).scopedAt 0 := by
  have hn := T.weaken nums_closed (m := 1) (by decide)
  have hr := T.weaken closed (m := 2) (by decide)
  have hp := T.weaken (body_closed p) (m := 2) (by decide)
  simp [pull,T.refinement,T.whenTrue,T.top,T.inc,T.diff,T.notP,T.squash,T.truth,T.nil,
    T.scopedAt,T.up,T.rename,hn,hr,hp]

theorem pull_minimal (p : Formula) : (pull p).minimal := by
  have hp := body_minimal p
  simp [pull,T.refinement,T.whenTrue,T.top,T.inc,T.diff,T.notP,T.squash,T.truth,T.nil,
    T.minimal,T.up,T.rename,nums_minimal,minimal,hp]

theorem pull_iff (p : Formula) (ν : Model) {v : Val} {n : Nat} (h : Serial v n) :
    (pull p).den ν v ↔ test p n := by
  rw [pull,T.den,T.eval_refinement,T.eval_top]
  simp only [any,true_and,T.eval_iUnion,T.eval_meet,T.eval_inc]
  have claim (z : Val) :
      T.eval ordinary (push (one z) (push (one v) ν)) (.prod (.var 1) (.var 0)) ⊑
        T.eval ordinary (push (one z) (push (one v) ν)) relation ↔
      relation.den (push (one z) (push (one v) ν)) (.cons v z) := by
    change pair (one v) (one z) ⊑ _ ↔ _
    rw [T.pair_one,T.one_sub]
  constructor
  · rintro ⟨_,z,k,⟨rfl,u⟩,q⟩
    obtain ⟨m,rfl⟩ := (nums_den ..).mp k
    have e := (entry_iff ..).mp ((claim _).mp u)
    exact (h.unique e).symm ▸ (body_iff ..).mp q
  · intro k
    exact ⟨.nil,_,(nums_den ..).mpr ⟨n,rfl⟩,⟨rfl,(claim _).mpr ((entry_iff ..).mpr h)⟩,
      (body_iff ..).mpr k⟩

/-- Natural codes of exactly the serializable values passing the
rank-one diagonal test. -/
def numeric := refineBy 0 (base nums)
  (.iUnion 0 self (inc 0 (.prod (.var 0) (.var 1)) (base relation)))

theorem valid_numeric : numeric.valid [] 0 := by
  have h : (base relation).valid [0,0] 0 :=
    valid_append (Γ := []) (base_valid (n := 0) closed) [0,0]
  have u : (Term.prod (.var 0) (.var 1)).valid [0,0] 0 := rfl
  have k : (Term.iUnion 0 self (inc 0 (.prod (.var 0) (.var 1)) (base relation))).valid [0] 0 :=
    Bool.and_eq_true_iff.mpr ⟨valid_append valid_self [0],valid_inc u h⟩
  exact Bool.and_eq_true_iff.mpr ⟨base_valid nums_closed,valid_select k (valid_here [] 0)⟩

theorem bounded_numeric : numeric.bounded 1 := by
  simp [numeric,refineBy,select,inc,notP,squash,diff,Term.bounded,base_bounded,bounded_self,Term.up,Term.rename,truth]

variable (ρ : Assignment)

theorem numeric_iff {v : Val} {n : Nat} (h : Serial v n) :
    eval ρ 0 numeric (Algebra.T.encode n) ↔ eval ρ 0 self v := by
  let σ := add (i := 0) (one (Algebra.T.encode n)) ρ
  rw [numeric,eval_refine,base_eval,nums_den,holds_some]
  have eq (w : Domain 0) : holds (add (one w) σ)
      (inc 0 (.prod (.var 0) (.var 1)) (base relation)) ↔ Serial w n := by
    rw [holds_inc,eval_prod,eval_var,eval_var,add_here]
    change product (i := 0) (one w) (σ 0 0) ⊑ _ ↔ _
    rw [show σ 0 0 = one (Algebra.T.encode n) from add_here ..,product_one,one_le,base_eval]
    exact entry_iff _ _ _
  rw [Term.closed valid_self σ ρ]
  constructor
  · rintro ⟨_,x,m,k⟩
    exact (Serial.injective ((eq x).mp k) h) ▸ m
  · intro m
    exact ⟨⟨n,rfl⟩,v,m,(eq v).mpr h⟩

/-- No formula of full standard second-order arithmetic defines the
same subset of ℕ, without parameters. The result is a definability
separation, not an assertion that the rank-one checker proves every
truth of a weaker calculus. -/
theorem beyond_second_order (p : Formula) :
    ¬∀ n, eval ρ 0 numeric (Algebra.T.encode n) ↔ test p n := by
  intro represents
  let liar := T.neg (pull p)
  obtain ⟨n,h⟩ := Serial.of_minimal (t := liar) (pull_minimal p)
  have e := ((self_iff ρ liar).symm.trans (numeric_iff ρ h).symm).trans
    ((represents n).trans (pull_iff p (fun _ => empty) h).symm)
  change (¬(pull p).den (fun _ => empty) (code liar)) ↔ _ at e
  exact (fun k => k (e.mp k)) fun u => e.mpr u u

end ProofSTT.Foundation.Hierarchy.Truth
