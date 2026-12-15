import ProofSTT.Foundation.Universe.Limit.Operations

/-! Conservative interpretation of arbitrary Ω expressions, including
open terms and full quantification over Ω types. -/
namespace ProofSTT.Foundation.Universe.Limit
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Hierarchy (Domain SetAt Tier)
universe u

def translate : Term → Term
  | .bot => .bot
  | .lit v => .lit v
  | .var j => .meet mixedTy (.var j)
  | .join a b => .join (translate a) (translate b)
  | .meet a b => .meet (translate a) (translate b)
  | .neg a => .meet mixedTy (.neg (translate a))
  | .prod a b => .prod (translate a) (translate b)
  | .arr a b => .arr (translate a) (translate b)
  | .iUnion a b => .iUnion (translate a) (translate b)
  | .all b => .all (translate b)
  | .box a => component (translate a)

theorem translate_valid {s : Term} {n} (p : s.valid n) : (translate s).valid n := by
  induction s generalizing n <;> simp only [translate,valid,Bool.and_eq_true] at p ⊢
  case box h => exact component_valid (h p)
  case neg h => exact ⟨Term.weaken mixed_valid (Nat.zero_le n),h p⟩
  case var => exact ⟨Term.weaken mixed_valid (Nat.zero_le n),p⟩
  all_goals first | rfl | (rename_i l r; exact ⟨l p.1,r p.2⟩) | (rename_i h; exact h p)

def model (ρ : Env.{u}) : Omega.Env := lower ∘ ρ

theorem model_push (ρ : Env.{u}) (X : Subset.{u}) :
    model (push X ρ) = Foundation.push (lower X) (model ρ) := by
  funext i; cases i <;> rfl

theorem correct (ρ : Env.{u}) (s) :
    eval ρ (translate s) = lift (Term.eval (model ρ) s) := by
  induction s generalizing ρ with
  | bot => exact onCarrier (fun _ k => k.elim) (fun _ => Iff.rfl)
  | lit v =>
    change one (runtime v) = _
    rw [← send_runtime]
    apply onCarrier
    · rintro _ rfl; exact ⟨_,trivial,rfl⟩
    · intro x; exact send_eq
  | var i =>
    rw [translate,eval_meet,mixed_eq]
    exact (lift_lower _).symm
  | join a b l r =>
    rw [translate,eval_join,l,r]
    apply onCarrier
    · exact fun _ h => h.elim (lift_into _ _) (lift_into _ _)
    · intro x; simp only [join,lift_send]; rfl
  | meet a b l r =>
    rw [translate,eval_meet,l,r]
    apply onCarrier
    · exact fun _ h => lift_into _ _ h.1
    · intro x; simp only [meet,lift_send]; rfl
  | neg a h =>
    rw [translate,eval_meet,mixed_eq,eval_neg,h]
    apply onCarrier (fun _ p => p.1)
    intro x; exact ⟨fun p k => p.2 (lift_send.mpr k),
      fun p => ⟨⟨_,trivial,rfl⟩,fun k => p (lift_send.mp k)⟩⟩
  | prod a b l r => rw [translate,eval_prod,l,r,lift_prod]; rfl
  | arr a b l r => rw [translate,eval_arr,l,r,lift_arrow]; rfl
  | box a h => exact eval_component (h ρ)
  | iUnion a b l r =>
    rw [translate,eval_iu,l]
    have eq (x : Omega.Obj) :
        family ρ (translate b) (send x) =
          lift (Term.eval (Foundation.push (one x) (model ρ)) b) := by
      rw [family,r,model_push,lower_one]
    apply Ty.ext
    · rintro _ ⟨_,⟨x,p,rfl⟩,k⟩
      rw [eq] at k
      obtain ⟨y,d,rfl⟩ := k; exact ⟨y,⟨x,p,d⟩,rfl⟩
    · rintro _ ⟨y,⟨x,p,d⟩,rfl⟩
      exact ⟨_,lift_send.mpr p,by rw [eq]; exact lift_send.mpr d⟩
  | all b h =>
    rw [translate]
    apply onCarrier
    · intro z k
      have t := (eval_all ..).mp k Ty.empty
      rw [h] at t; exact lift_into _ _ t
    · intro x; rw [eval_all,Term.eval_all]
      constructor
      · intro p X; have t := p (lift X)
        rw [h,model_push,lower_lift,lift_send] at t
        exact t
      · intro p X; rw [h,model_push,lift_send]; exact p _

theorem inclusion (a b : Term) :
    (∀ ρ : Env.{u}, eval ρ (translate a) ⊑ eval ρ (translate b)) ↔
      ∀ σ, Term.eval σ a ⊑ Term.eval σ b := by
  simp only [correct,lift_sub]
  constructor
  · intro p σ; have e : model.{u} (lift ∘ σ) = σ := by funext i; simp [model]
    simpa only [e] using p (lift ∘ σ)
  · exact fun p _ => p _

end ProofSTT.Foundation.Universe.Limit
