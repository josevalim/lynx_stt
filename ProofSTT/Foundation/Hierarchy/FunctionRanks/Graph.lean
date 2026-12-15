import ProofSTT.Foundation.Hierarchy.FunctionRanks.Tree
import ProofSTT.Foundation.Hierarchy.Tarski.Naturality
import ProofSTT.Foundation.Hierarchy.Proof.Fixed

/-!
The tree encoding is available in the type grammar. The graph lives
at the *input* level. Recursion observes its argument positively,
as the domain of two indexed unions, never under a box.
-/
namespace ProofSTT.Foundation.Hierarchy
open Term Ty

theorem Term.independent_of_valid {Γ : Scope} {i n : Nat} {t : Term}
    (h : t.valid Γ i) (e : Γ.length ≤ n) : independent n t := by
  induction t generalizing Γ i n with
  | bot | lit => rfl
  | var j =>
    have u := List.getElem?_eq_some_iff.mp (beq_iff_eq.mp (show Γ[j]? == some i from h))
    obtain ⟨l,_⟩ := u
    simp [independent,Nat.ne_of_lt (Nat.lt_of_lt_of_le l e)]
  | neg a ih => exact ih h e
  | box a ih => cases i <;> first | contradiction | exact ih h e
  | all j b ih => exact ih (Γ := j::Γ) (i := i) h (Nat.succ_le_succ e)
  | join a b l r | meet a b l r | prod a b l r =>
    simp only [valid,Bool.and_eq_true] at h
    exact Bool.and_eq_true_iff.mpr ⟨l h.1 e,r h.2 e⟩
  | arr a b l r =>
    simp only [valid,Bool.and_eq_true] at h
    exact Bool.and_eq_true_iff.mpr ⟨l h.1.2 e,r h.2 e⟩
  | iUnion j a b l r =>
    simp only [valid,Bool.and_eq_true] at h
    exact Bool.and_eq_true_iff.mpr ⟨l h.1 e,r h.2 (Nat.succ_le_succ e)⟩

namespace FunctionRanks
variable (k : Nat)

def leaf := ex k (.prod (.box (.var 0)) (.box (.prod (Universes.token k false) (.var 0))))
def head (p : Term) := Mixed.first (.id (i := k+1)) p
def tail (p : Term) := decodeSet k (Mixed.second (.id (i := k+1)) p)
def branch (l r : Term) := Term.prod (.prod (head k l) (head k r)) (.box
  (.join (Universes.token k true) (.join
    (.prod (Universes.token k false) (tail k l))
    (.prod (Universes.token k true) (tail k r)))))

def layer : Term := .join (leaf k)
  (.iUnion (k+1) (.var 0) (.iUnion (k+1) (.var 1) (branch k (.var 1) (.var 0))))

def table := mu (k+1) (layer k)

theorem leaf_valid (Γ : Scope) : (leaf k).valid Γ (k+1) :=
  valid_ex (valid_prod (valid_box (valid_here ..))
    (valid_box (valid_prod (Universes.token_valid ..) (valid_here ..))))

theorem branch_valid {Γ : Scope} {l r : Term} (s : l.valid Γ (k+1)) (t : r.valid Γ (k+1)) :
    (branch k l r).valid Γ (k+1) :=
  valid_prod (valid_prod (Mixed.valid_first _ s) (Mixed.valid_first _ t))
    (valid_box (valid_join (Universes.token_valid ..) (valid_join
      (valid_prod (Universes.token_valid ..) (valid_decode (Mixed.valid_second _ s)))
      (valid_prod (Universes.token_valid ..) (valid_decode (Mixed.valid_second _ t))))))

theorem layer_valid (Γ : Scope) : (layer k).valid ((k+1)::Γ) (k+1) :=
  let v := valid_here Γ (k+1)
  valid_join (leaf_valid k _) (valid_union v (valid_union (valid_up v _)
    (branch_valid k (valid_up (valid_here ..) _) (valid_here ..))))

theorem valid (Γ : Scope) : (table k).valid Γ (k+1) := valid_mu (layer_valid k Γ)

theorem positive : (layer k).positive :=
  let l := independent_ok (independent_of_valid (leaf_valid k []) (Nat.le_refl 0)) true
  let a := valid_here [] (k+1)
  let r := independent_ok (independent_of_valid (branch_valid k (valid_up a _) (valid_here ..))
    (Nat.le_refl 2)) true
  Bool.and_eq_true_iff.mpr ⟨l,Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,r⟩⟩⟩

def row (x : Domain (k+1)) := node (k+1) x (Hierarchy.box (tree k x))
def graph : SetAt (k+1) := fun z => ∃ x, z = row k x

theorem leaf_eval (ρ : Assignment) (z : Domain (k+1)) :
    eval ρ (k+1) (leaf k) z ↔ ∃ A : SetAt k, z = row k (.box A) := by
  simp only [leaf,eval_ex,eval_prod,eval_box,eval_var,add_here,Universes.token_eval]
  apply exists_congr; intro A
  rw [product_one (i := k+1)]
  rfl

theorem branch_eval (ρ : Assignment) {l r : Term} {x y : Domain (k+1)}
    (s : eval ρ (k+1) l = one (row k x)) (t : eval ρ (k+1) r = one (row k y)) :
    eval ρ (k+1) (branch k l r) = one (row k (.pair x y)) := by
  have a {p : Term} {v} (h : eval ρ (k+1) p = one (row k v)) :
      eval ρ (k+1) (head k p) = one v :=
    Mixed.eval_first .id .id _ (X := v) (Y := Hierarchy.box (tree k v)) h
  have b {p : Term} {v} (h : eval ρ (k+1) p = one (row k v)) :
      eval ρ k (tail k p) = tree k v := by
    rw [tail,eval_decode,Mixed.eval_second .id .id ρ (X := v) (Y := Hierarchy.box (tree k v)) h]
    exact union_one _
  rw [branch,eval_prod,eval_prod,a s,a t,product_one,eval_box]
  have e (i : Nat) (p q : Term) :
      eval ρ i (.join p q) = eval ρ i p ⋓ eval ρ i q := rfl
  simp only [e,Universes.token_eval,eval_prod,b s,b t]
  rw [product_one (i := k+1)]
  rfl

end FunctionRanks
end ProofSTT.Foundation.Hierarchy
