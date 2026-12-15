import ProofSTT.Foundation.Hierarchy.Recursor.Vectors
import ProofSTT.Foundation.Hierarchy.Examples

/-!
Lengths are unique and the union of the runtime fibers agrees with
the original list type. The equation for successor is also a checked
inclusion in both directions, for every element type and index.
-/
namespace ProofSTT.Foundation.Hierarchy.Vectors
open Term Ty Higher Higher.Peano Recursor Derivation

theorem distinct (i : Nat) (x y : Domain i) : (promote i).point Val.nil ≠ node i x y := by
  cases i with
  | zero => change Val.nil ≠ Val.cons x y; simp
  | succ k =>
    rw [Promotion.unique (promote (k+1)) (.step (promote k))]
    change Tier.box _ ≠ Tier.pair _ _
    simp

theorem len_unique {i : Nat} {A B : SetAt i} {x : Domain i} {m n : Nat}
    (l : lengthAt i A m x) (r : lengthAt i B n x) : m = n := by
  induction m generalizing n x with
  | zero =>
    cases n with
    | zero => rfl
    | succ n =>
      obtain ⟨a,b,rfl,_⟩ := r
      exact False.elim (distinct i a b (Eq.symm l))
  | succ m ih =>
    obtain ⟨a,b,rfl,_,h⟩ := l
    cases n with
    | zero => exact False.elim (distinct i a b (Eq.symm r))
    | succ n => exact congrArg Nat.succ (ih h ((at_succ B n a b).mp r).2)

theorem runtime (a : VTy) (n) : lengthAt 0 a n = lists.vec a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [lengthAt,ih,base_product]
    funext x
    cases x <;> rfl

def forget (a : Term) := Term.iUnion 0 numbers (vec 0 a.up (.var 0))

theorem all_lengths (ρ : Assignment) (a : Term) :
    eval ρ 0 (forget a) = lists (eval ρ 0 a) := by
  rw [lists.indexed]
  funext v
  apply propext
  have e (n : Nat) : eval (atNumber ρ n) 0 (vec 0 a.up (.var 0)) = lists.vec (eval ρ 0 a) n := by
    rw [eval_vec (m := n) (by simp [atNumber]),runtime,atNumber,eval_up]
  constructor
  · rintro ⟨x,h,p⟩
    obtain ⟨n,rfl⟩ := (numbers_iff ..).mp h
    exact ⟨n,by rw [← e]; exact p⟩
  · rintro ⟨n,h⟩
    exact ⟨number n,nats.mem _ n,show eval (atNumber ρ n) 0 (vec 0 a.up (.var 0)) v by rwa [e]⟩

def sequenceProof (i : Nat) :=
  generalize (Δ := []) (formation (Scoped.nil [i]) (valid_here [] i))

def zeroProof (i : Nat) :=
  generalize (Δ := []) (zeroEq (Scoped.nil [i]) (valid_here [] i))

def successorProof (i : Nat) :=
  let w := (Scoped.nil [i]).extend (numbersValid _)
  let n : Proof _ _ (typed 0 (.var 0) numbers) := variable0 w
  generalize (Δ := []) (universal (succEq (valid_up (valid_here [] i) 0) n))

def examples : List Examples.Checked := [
  ⟨"vectorTypes",(sequenceProof 0).certificate,(sequenceProof 0).accepted⟩,
  ⟨"vectorSucc",(successorProof 0).certificate,(successorProof 0).accepted⟩]

end ProofSTT.Foundation.Hierarchy.Vectors
