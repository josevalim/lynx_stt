import ProofSTT.Foundation.Omega.Pure.Runtime

/-!
The represented objects form a definable carrier. Using two cases for
products ensures that an ordinary runtime pair gets exactly the code
that the arithmetized machine expects, even below mixed nodes.
-/
namespace ProofSTT.Foundation.Omega.Pure
open Term Ty Reduction

def mixed (a b : Term) :=
  Term.prod (.prod truth truth) (diff (.prod a b) (.prod values values))

def structureStep := Term.join values (.join (diff atoms truth) (mixed (.var 0) (.var 0)))
def space := mu structureStep
def combine (a b : Term) := Term.join (pairs a b) (mixed a b)

theorem mixed_at (ρ a b z) :
    eval ρ (mixed a b) z ↔ ∃ x y, eval ρ a x ∧ eval ρ b y ∧
      ¬(image serial any x ∧ image serial any y) ∧ z = tag x y := by
  rw [mixed,eval_prod,eval_prod,eval_truth,product_one,diff,eval_meet,eval_prod,eval_neg,
    eval_prod,eval_values]
  cases z with
  | base | box => simp [product,tag]
  | pair h t =>
    cases t with
    | base | box => simp [product,tag,Ty.meet]
    | pair =>
      simp only [product,Ty.meet,Ty.neg,tag,Obj.pair.injEq,one]
      constructor
      · rintro ⟨rfl,⟨l,r⟩,k⟩; exact ⟨_,_,l,r,k,rfl,rfl,rfl⟩
      · rintro ⟨x,y,l,r,k,rfl,rfl,rfl⟩; exact ⟨rfl,⟨l,r⟩,k⟩

theorem serial_iff (x) : image serial any (code x) ↔ height x = 0 := by
  constructor
  · rintro ⟨v,_,e⟩; rw [at_serial.mp e,height_runtime]
  · exact fun h => ⟨_,trivial,code_low h⟩

theorem high (x y) : ¬(image serial any (code x) ∧ image serial any (code y)) ↔
    height (.pair x y) ≠ 0 := by rw [serial_iff,serial_iff,height]; omega

theorem eval_structure (ρ X z) :
    eval (push X ρ) structureStep z ↔ image serial any z ∨ unused z ∨
      ∃ x y, X x ∧ X y ∧ ¬(image serial any x ∧ image serial any y) ∧ z = tag x y := by
  rw [structureStep,eval_join,eval_values,eval_join,diff,eval_meet,eval_atoms,eval_neg,eval_truth]
  exact or_congr Iff.rfl (or_congr Iff.rfl (mixed_at ..))

theorem structure_mono (ρ : Env) : MonotoneAt ρ structureStep := by
  intro X Y k z m
  rw [eval_structure] at m ⊢
  refine Or.imp_right (Or.imp_right ?_) m
  rintro ⟨x,y,l,r,u⟩
  exact ⟨x,y,k x l,k y r,u⟩

theorem eval_universe (ρ) : eval ρ space = represented := by
  apply Ty.ext
  · apply least
    intro z h
    rcases (eval_structure ..).mp h with
      ⟨v,_,rfl⟩|u|⟨_,_,⟨x,_,rfl⟩,⟨y,_,rfl⟩,k,rfl⟩
    · exact ⟨_,trivial,(code_runtime v).symm⟩
    · obtain ⟨⟨i,X⟩,e⟩ := label_frame.onto z u
      exact ⟨.box i X,trivial,e⟩
    · exact ⟨_,trivial,(code_pair ((high x y).mp k)).symm⟩
  · rintro _ ⟨x,u,rfl⟩
    clear u
    rw [space,eval_mu]
    intro X c
    induction x with
    | base v _ => exact c _ ((eval_structure ..).mpr (.inl ⟨v,trivial,rfl⟩))
    | box i Y => exact c _ ((eval_structure ..).mpr (.inr (.inl (label_frame.into _))))
    | pair a b l r =>
      apply c
      rw [eval_structure]
      by_cases h : height (.pair a b) = 0
      · exact .inl ⟨_,trivial,code_low h⟩
      · exact .inr (.inr ⟨_,_,l,r,(high a b).mpr h,code_pair h⟩)

theorem eval_combine {ρ a b A B} (h : eval ρ a = image code A) (k : eval ρ b = image code B) :
    eval ρ (combine a b) = image code (product A B) := by
  funext z; apply propext
  rw [combine,eval_join,eval_pairs h k,Ty.join,mixed_at,h,k]
  constructor
  · rintro (⟨_,⟨v,u,rfl⟩,rfl⟩|⟨_,_,⟨x,l,rfl⟩,⟨y,r,rfl⟩,d,rfl⟩)
    · exact ⟨_,u,rfl⟩
    · exact ⟨.pair x y,⟨l,r⟩,(code_pair ((high x y).mp d)).symm⟩
  · rintro ⟨w,u,rfl⟩
    by_cases q : height w = 0
    · rw [low q] at u ⊢
      exact .inl ⟨_,⟨_,u,rfl⟩,rfl⟩
    · cases w with
      | base | box => contradiction
      | pair x y =>
        exact .inr ⟨_,_,⟨x,u.1,rfl⟩,⟨y,u.2,rfl⟩,(high x y).mpr q,code_pair q⟩

theorem values_closed {n} : ClosedAt n values :=
  check_valid _ ClosedAt.empty ClosedAt.empty

theorem mixed_closed {n a b} (l : ClosedAt n a) (r : ClosedAt n b) : ClosedAt n (mixed a b) :=
  (ClosedAt.zero.product ClosedAt.zero).product
    ((l.product r).both (values_closed.product values_closed).negation)

theorem universe_closed {n} : ClosedAt n space := by
  have v := ClosedAt.var (Nat.zero_lt_succ n)
  have leaf : ClosedAt (n+1) atoms := ⟨rfl,rfl⟩
  exact (values_closed.union ((leaf.both ClosedAt.zero.negation).union (mixed_closed v v))).lfp

end ProofSTT.Foundation.Omega.Pure
