import ProofSTT.Foundation.Hierarchy.Rank.Numeric.Runtime
import ProofSTT.Foundation.Hierarchy.Recursion

/-!
The valid code carrier at level zero is the image of all machine
values. At the next level it is generated from boxes of subsets of
the preceding carrier and arbitrary finite pairs. Its construction
uses no binder above the rank of the carrier itself.
-/
namespace ProofSTT.Foundation.Hierarchy.Rank.Numeric
open Term Ty

def layer (i : Nat) (a : Term) := Term.join (power i a.up) (.prod (.var 0) (.var 0))
def carrier : Nat → Term
  | 0 => binary T.top .bot .bot
  | i+1 => mu (i+1) (layer i (carrier i))

theorem carrier_valid (Γ : Scope) (i : Nat) : (carrier i).valid Γ i := by
  induction i with
  | zero => exact binary_valid T.top (a := .bot) (b := .bot) rfl rfl
  | succ i ih =>
    apply valid_mu
    exact Bool.and_eq_true_iff.mpr ⟨valid_power (valid_up ih _),Bool.and_eq_true_iff.mpr
      ⟨valid_here ..,valid_here ..⟩⟩

theorem layer_iff (ρ : Assignment) (i : Nat) (X : SetAt (i+1)) (v : Domain (i+1))
    (h : eval ρ i (carrier i) = good i) :
    eval (add X ρ) (i+1) (layer i (carrier i)) v ↔
      (∃ A : SetAt i, v = box (pushSet A)) ∨ product X X v := by
  rw [layer,eval_join,eval_power,eval_up,h,eval_prod,eval_var,add_here]
  apply or_congr_left
  constructor
  · rintro ⟨A,m,e⟩
    obtain ⟨B,rfl⟩ := (bounded_image (name i) A).mp m
    exact ⟨B,e⟩
  · rintro ⟨A,rfl⟩
    exact ⟨_,(bounded_image (name i) _).mpr ⟨A,rfl⟩,rfl⟩

theorem eval_carrier (ρ : Assignment) (i) : eval ρ i (carrier i) = good i := by
  induction i with
  | zero =>
    rw [carrier,eval_binary]
    funext z; apply propext
    exact ⟨by rintro ⟨x,_,e⟩; exact ⟨x,e⟩,by rintro ⟨x,e⟩; exact ⟨x,fun h => h,e⟩⟩
  | succ i ih =>
    funext z; apply propext
    rw [carrier,eval_mu]
    constructor
    · intro h
      apply h
      intro v m
      rcases (layer_iff _ _ _ _ ih).mp m with ⟨X,rfl⟩|⟨_,_,rfl,⟨x,rfl⟩,y,rfl⟩
      · exact ⟨box X,rfl⟩
      · exact ⟨node (i+1) x y,rfl⟩
    · rintro ⟨v,rfl⟩ X step
      change Tier (Domain i) at v
      induction v with
      | box A => exact step _ ((layer_iff _ _ _ _ ih).mpr (.inl ⟨A,rfl⟩))
      | pair l r u v => exact step _ ((layer_iff _ _ _ _ ih).mpr (.inr ⟨_,_,rfl,u,v⟩))

def restricted (j : Nat) (b : Term) := Term.all j
  (.join (.neg (select (inc j (.var 0) (carrier j).up) top)) b)

theorem restricted_valid {Γ : Scope} {i j} {b : Term} (h : b.valid (j::Γ) i) :
    (restricted j b).valid Γ i := by
  have t := valid_inc (valid_here Γ j) (valid_up (carrier_valid Γ j) j)
  exact Bool.and_eq_true_iff.mpr ⟨valid_select t (a := top) rfl,h⟩

theorem eval_restricted (ρ : Assignment) (i j : Nat) (b : Term) (z : Domain i) :
    eval ρ i (restricted j b) z ↔ ∀ X : SetAt j, eval (add (pushSet X) ρ) i b z := by
  simp only [restricted,Term.eval_all,eval_join,eval_neg,eval_select,holds_inc,eval_var,add_here,
    eval_up,eval_carrier,eval_top,and_true,Classical.or_iff_not_imp_left,Classical.not_not]
  constructor
  · exact fun h X => h _ ((bounded_image (name j) _).mpr ⟨X,rfl⟩)
  · intro h A m
    obtain ⟨X,rfl⟩ := (bounded_image (name j) A).mp m
    exact h X

end ProofSTT.Foundation.Hierarchy.Rank.Numeric
