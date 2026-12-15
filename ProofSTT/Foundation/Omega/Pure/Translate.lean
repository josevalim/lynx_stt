import ProofSTT.Foundation.Omega.Pure.Carrier
import ProofSTT.Foundation.Omega.Reduction.Eliminate

/-!
The second translation runs after eliminating the box operation.
Complement and type quantification must be relativized to the coded
carrier. Both sorts of binder commute with the representation.
-/
namespace ProofSTT.Foundation.Omega.Pure
open Term Ty Reduction

def numeral : Nat → Term
  | 0 => truth
  | n+1 => .prod truth (numeral n)

theorem numeral_eq (ρ n) : eval ρ (numeral n) = one (num n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [numeral,eval_prod,eval_truth,ih,product_one]; rfl

theorem numeral_valid {n} (i) : ClosedAt n (numeral i) := by
  induction i with
  | zero => exact ClosedAt.zero
  | succ _ ih => exact ClosedAt.zero.product ih

def translate : Term → Term
  | .bot => .bot
  | .lit v => numeral (Algebra.Upper.value v)
  | .var n => .var n
  | .join a b => .join (translate a) (translate b)
  | .meet a b => .meet (translate a) (translate b)
  | .neg t => diff space (translate t)
  | .arr a b => calls (translate a) (translate b)
  | .prod a b => combine (translate a) (translate b)
  | .iUnion a b => .iUnion (translate a) (translate b)
  | .all b => forSets space (translate b)
  | .box _ => .bot

theorem translate_valid {n t} (s : valid n t) : ClosedAt n (translate t) := by
  induction t generalizing n <;> simp only [valid,Bool.and_eq_true] at s
  case bot | box => exact ClosedAt.empty
  case var => exact ⟨s,rfl⟩
  case lit => exact numeral_valid _
  case join l r => exact (l s.1).union (r s.2)
  case meet l r => exact (l s.1).both (r s.2)
  case neg k => exact universe_closed.both (k s).negation
  case arr l r => exact check_valid _ (l s.1) (r s.2)
  case prod l r => exact (check_valid _ (l s.1) (r s.2)).union (mixed_closed (l s.1) (r s.2))
  case iUnion l r => exact (l s.1).bind (r s.2)
  case all k =>
    have u := (ClosedAt.var (Nat.zero_lt_succ n)).incidence universe_closed.up
    exact ((((ClosedAt.zero.both u).bind ClosedAt.empty.negation.up).negation).union (k s)).quant

def inputs (ρ : Env) : Env := fun i => image code (ρ i)
theorem inputs_push (ρ X) : inputs (push X ρ) = push (image code X) (inputs ρ) :=
  funext fun i => by cases i <;> rfl
theorem image_one (z) : image code (one z) = one (code z) := by
  funext v; simp [image,one]

theorem over_images (ρ b z) : eval ρ (forSets space b) z ↔
    ∀ X, eval (push (image code X) ρ) b z := by
  simp only [forSets,eval_all,eval_guard,holds_inc,eval_up,eval_universe,eval_var,push]
  constructor
  · exact fun h X => h _ (code_frame.image_in X)
  · intro h A m; simpa only [code_frame.restore m] using h (fun x => A (code x))

theorem image_eq {A B} (h : A ⊑ represented) (k : ∀ x, A (code x) ↔ B x) :
    A = image code B := by
  funext z; apply propext
  constructor
  · intro m
    obtain ⟨x,rfl⟩ := code_frame.onto z (h _ m)
    exact ⟨x,(k x).mp m,rfl⟩
  · rintro ⟨x,u,rfl⟩; exact (k x).mpr u

theorem translate_eval {t : Term} (p : plain t) (ρ : Env) :
    eval (inputs ρ) (translate t) = image code (eval ρ t) := by
  induction t generalizing ρ <;> simp only [plain,Bool.and_eq_true] at p
  case box => contradiction
  case bot => exact image_eq (fun _ m => False.elim m) (fun _ => Iff.rfl)
  case var => rfl
  case lit => rw [translate,numeral_eq,eval_lit,image_one,code_runtime]; rfl
  case join l r =>
    rw [translate,eval_join,l p.1,r p.2,eval_join]
    exact image_eq (fun _ m => m.elim (code_frame.image_in _ _) (code_frame.image_in _ _))
      (by simp [Ty.join,code_frame.at_image])
  case meet l r =>
    rw [translate,eval_meet,l p.1,r p.2,eval_meet]
    exact image_eq (fun _ m => code_frame.image_in _ _ m.1) (by simp [Ty.meet,code_frame.at_image])
  case neg k =>
    rw [translate,diff,eval_meet,eval_neg,eval_universe,k p,eval_neg]
    apply image_eq (fun _ m => m.1)
    intro x; rw [Ty.meet,Ty.neg,code_frame.at_image]
    exact and_iff_right (code_frame.into _)
  case arr l r => exact eval_calls (l p.1 _) (r p.2 _)
  case prod l r => exact eval_combine (l p.1 _) (r p.2 _)
  case iUnion a b l r =>
    funext z; apply propext
    rw [translate,eval_union,l p.1]
    have at_x (x) : eval (push (one (code x)) (inputs ρ)) (translate b) =
        image code (eval (push (one x) ρ) b) := by
      rw [← r p.2,inputs_push,image_one]
    constructor
    · rintro ⟨_,⟨x,u,rfl⟩,m⟩
      rw [at_x] at m
      obtain ⟨v,k,rfl⟩ := m
      exact ⟨v,⟨x,u,k⟩,rfl⟩
    · rintro ⟨v,⟨x,u,k⟩,rfl⟩
      exact ⟨_,⟨x,u,rfl⟩,by rw [at_x]; exact ⟨v,k,rfl⟩⟩
  case all b k =>
    have at_x (X) : eval (push (image code X) (inputs ρ)) (translate b) =
        image code (eval (push X ρ) b) := by rw [← k p,inputs_push]
    rw [translate]
    apply image_eq
    · intro z m
      have u := (over_images ..).mp m empty
      rw [at_x] at u; exact code_frame.image_in _ _ u
    · intro z
      simp only [over_images,at_x,code_frame.at_image,eval_all]

end ProofSTT.Foundation.Omega.Pure
