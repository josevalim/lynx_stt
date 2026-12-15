import ProofSTT.Foundation.Omega.Recursion
import ProofSTT.Foundation.Omega.Translate
import ProofSTT.Foundation.Hierarchy.Truth.Code

/-!
The relation between numerals and their domains is definable by
one positive recursive type. The rank input can now be a variable.
-/
namespace ProofSTT.Foundation.Omega
open Ty

def num (i : Nat) := runtime (T.encode i)
@[simp] theorem num_eq {i j} : num i = num j ↔ i = j :=
  ⟨fun h => by simpa using congrArg Hierarchy.Truth.index (runtime_inj h),congrArg num⟩

namespace Term

def ladder (r : Term) := join (.prod truth (region 0))
  (.iUnion top (.iUnion (fiber r.up (.var 0))
    (.prod (.prod truth (.var 1)) (next (peers (.var 0))))))

def ranks := mu (ladder (.var 0))
def rankAt (i : Term) := fiber ranks i
def numbers := collect (squash (rankAt (.var 0)))

theorem ladder_valid : (ladder (.var 0)).valid 1 := by decide +kernel
theorem ladder_positive : (ladder (.var 0)).positive := by decide +kernel
theorem ranks_valid : ranks.valid 0 := valid_mu ladder_valid

theorem fiber_valid {n} {a x : Term} (h : a.valid n) (k : x.valid n) :
    (fiber a x).valid n := by
  simp [fiber,collect,refineBy,select,inc,notP,squash,truth,diff,top,valid,h,k]

theorem rankAt_valid {n} {i : Term} (s : i.valid n) : (rankAt i).valid n :=
  fiber_valid (weaken ranks_valid (Nat.zero_le n)) s
theorem numbers_valid : numbers.valid 0 := by decide +kernel

theorem eval_ladder (ρ : Env) (X : Subset) (z : Obj) :
    eval (push X ρ) (ladder (.var 0)) z ↔
      (∃ y, z = .pair (num 0) y ∧ carrier 0 y) ∨
      ∃ x y w, X (.pair x y) ∧ z = .pair (.pair (num 0) x) w ∧
        eval (push (one y) (push (one x) (push X ρ))) (next (peers (.var 0))) w := by
  have prod_iff (A x z) : product (one x) A z ↔ ∃ y, z = .pair x y ∧ A y := by
    cases z <;> simp [product,one,and_assoc]
  simp only [ladder,eval_join,Ty.join,eval_prod,eval_truth,region_eq,eval_union,
    eval_top,Ty.any,true_and]
  apply or_congr (prod_iff ..)
  apply exists_congr; intro x
  apply exists_congr; intro y
  rw [eval_fiber _ _ _ (u := x) (by rfl),eval_up]
  change X (.pair x y) ∧ product (product (one (num 0)) (one x)) _ _ ↔ _
  rw [product_one,prod_iff,← exists_and_left]

def spec : Subset := fun z => ∃ i x, z = .pair (num i) (embed i x)

theorem ranks_eq (ρ : Env) : eval ρ ranks = spec := by
  apply Ty.ext
  · apply least
    intro z h
    rcases (eval_ladder ..).mp h with ⟨_,rfl,u,rfl⟩|⟨x,y,w,⟨i,u,e⟩,rfl,q⟩
    · exact ⟨0,u,rfl⟩
    · obtain ⟨rfl,rfl⟩ := Obj.pair.inj e
      rw [next_level (peers_one (x := u) rfl)] at q
      obtain ⟨w,rfl⟩ := q
      exact ⟨i+1,w,rfl⟩
  · rintro _ ⟨i,x,rfl⟩
    rw [ranks,eval_mu]
    intro X c
    induction i with
    | zero => exact c _ ((eval_ladder ..).mpr (.inl ⟨_,rfl,belongs _⟩))
    | succ i ih =>
      obtain ⟨_,y,rfl⟩ := inhabited i
      refine c _ ((eval_ladder ..).mpr (.inr ⟨_,_,_,ih y,rfl,?_⟩))
      rw [next_level (peers_one (x := y) rfl)]
      exact belongs _

theorem rank_eq {ρ : Env} {t : Term} {i : Nat} (h : eval ρ t = one (num i)) :
    eval ρ (rankAt t) = carrier i := by
  funext v; apply propext
  rw [rankAt,eval_fiber _ _ _ h,ranks_eq]
  constructor
  · rintro ⟨j,x,k⟩
    obtain ⟨m,e⟩ := Obj.pair.inj k
    obtain rfl := num_eq.mp m; exact ⟨_,e⟩
  · rintro ⟨x,rfl⟩; exact ⟨_,x,rfl⟩

theorem eval_numbers (ρ : Env) (v) : eval ρ numbers v ↔ ∃ i, v = num i := by
  rw [numbers,eval_collect,holds_squash]
  constructor
  · rintro ⟨w,h⟩
    rw [rankAt,eval_fiber _ _ _ (u := v) (by rfl),ranks_eq] at h
    obtain ⟨i,x,e⟩ := h; exact ⟨i,(Obj.pair.inj e).1⟩
  · rintro ⟨i,rfl⟩
    rw [rank_eq (i := i) rfl]
    exact inhabited i

theorem holds_numbers (ρ : Env) (b) : holds ρ (every numbers b) ↔
    ∀ i, holds (push (one (num i)) ρ) b := by
  simp [holds_every,eval_numbers]

theorem holds_runtime (ρ : Env) (b) : holds ρ (every (region 0) b) ↔
    ∀ x : Val, holds (push (one (runtime x)) ρ) b := by
  simp [holds_every,region_eq,carrier,embed]

end Term
end ProofSTT.Foundation.Omega
