import ProofSTT.Foundation.Universe.Region
import ProofSTT.Foundation.Dependent

/-!
A direct embedding of the runtime algebra. Complements and variables are
restricted to the definable runtime region. Quantification remains full,
since restriction is onto the set of all subsets of runtime values.
-/
namespace ProofSTT.Foundation.Universe.Program
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
universe u

def base : T → Term
  | .bot => .bot
  | .lit v => .lit v
  | .var n => .meet region (.var n)
  | .join a b => .join (base a) (base b)
  | .meet a b => .meet (base a) (base b)
  | .neg a => .meet region (.neg (base a))
  | .prod a b => .prod (base a) (base b)
  | .arr a b => .arr (base a) (base b)
  | .iUnion a b => .iUnion (base a) (base b)
  | .all b => .all (base b)

theorem base_valid {t : T} {n} (p : t.scopedAt n) : (base t).valid n := by
  induction t generalizing n <;> simp only [base,valid,T.scopedAt,Bool.and_eq_true] at p ⊢
  case neg h => exact ⟨Term.weaken region_valid (Nat.zero_le n),h p⟩
  case var => exact ⟨Term.weaken region_valid (Nat.zero_le n),p⟩
  all_goals first | rfl | (rename_i l r; exact ⟨l p.1,r p.2⟩) | (rename_i h; exact h p)

def model (ρ : Env.{u}) : Model := slice ∘ ρ

theorem model_push (ρ : Env.{u}) (X : Subset.{u}) :
    model (push X ρ) = Foundation.push (slice X) (model ρ) := by
  funext i; cases i <;> rfl

theorem restrict_rt {X : Subset.{u}} {A : VTy} (k : X ⊑ spread any)
    (e : ∀ v, X (runtime v) ↔ A v) : X = spread A := by
  apply Ty.ext
  · intro x h
    obtain ⟨a,_,rfl⟩ := k _ h
    exact at_runtime.mpr ((e a).mp h)
  · rintro _ ⟨a,h,rfl⟩; exact (e a).mpr h

theorem slice_one (x : Val) : slice.{u} (one (runtime x)) = one x := by
  funext y; exact propext (runtime_eq y x)

theorem spread_prod (A B : VTy) :
    product.{u} (spread A) (spread B) = spread (pair A B) := by
  apply Ty.ext
  · rintro _ ⟨_,_,rfl,⟨a,p,rfl⟩,⟨b,q,rfl⟩⟩; exact ⟨.cons a b,⟨p,q⟩,rfl⟩
  · rintro _ ⟨v,h,rfl⟩
    cases v with
    | cons a b => exact at_node.mpr ⟨at_runtime.mpr h.1,at_runtime.mpr h.2⟩
    | _ => contradiction

theorem inside (A : VTy) : spread.{u} A ⊑ spread any := by
  rintro _ ⟨a,_,rfl⟩; exact ⟨a,trivial,rfl⟩

theorem eval_base (ρ : Env.{u}) (t : T) : eval ρ (base t) = spread (t.den (model ρ)) := by
  induction t generalizing ρ with
  | bot => exact restrict_rt (fun _ k => k.elim) (fun _ => Iff.rfl)
  | lit v =>
    exact restrict_rt (by rintro _ rfl; exact ⟨v,trivial,rfl⟩) (fun w => runtime_eq w v)
  | var i =>
    rw [base,eval_meet,eval_region]
    exact restrict_rt (fun _ h => h.1) (fun v =>
      ⟨And.right,fun p => ⟨⟨v,trivial,rfl⟩,p⟩⟩)
  | join a b l r =>
    rw [base,eval_join,l,r]
    apply restrict_rt
    · exact fun _ h => h.elim (inside _ _) (inside _ _)
    · intro v; simp only [join,at_runtime]; rfl
  | meet a b l r =>
    rw [base,eval_meet,l,r]
    apply restrict_rt
    · exact fun _ h => inside _ _ h.1
    · intro v; simp only [meet,at_runtime]; rfl
  | neg a h =>
    rw [base,eval_meet,eval_region,eval_neg,h]
    apply restrict_rt (fun _ p => p.1)
    intro x; exact ⟨fun p k => p.2 (at_runtime.mpr k),
      fun p => ⟨⟨_,trivial,rfl⟩,fun k => p (at_runtime.mp k)⟩⟩
  | prod a b l r => rw [base,eval_prod,l,r,spread_prod]; rfl
  | arr a b l r => rw [base,eval_arr,l,r,arrow,slice_spread,slice_spread]; rfl
  | iUnion a b l r =>
    rw [base]
    have eq (x : Val) :
        eval (push (one (runtime x)) ρ) (base b) =
          spread (b.den (Foundation.push (one x) (model ρ))) := by
      rw [r,model_push,slice_one]
    apply Ty.ext
    · intro v h
      rw [eval_union,l] at h
      obtain ⟨_,⟨x,p,rfl⟩,k⟩ := h
      rw [eq] at k
      obtain ⟨y,d,rfl⟩ := k; exact ⟨y,⟨x,p,d⟩,rfl⟩
    · rintro _ ⟨y,⟨x,p,d⟩,rfl⟩
      rw [eval_union,l]; exact ⟨_,at_runtime.mpr p,by rw [eq]; exact at_runtime.mpr d⟩
  | all b h =>
    rw [base]
    apply restrict_rt
    · intro z k
      have t := (eval_all ..).mp k Ty.empty
      rw [h] at t; exact inside _ _ t
    · intro x; rw [eval_all,T.den,T.eval_all]
      constructor
      · intro p X; have t := p (spread X)
        rw [h,model_push,slice_spread,at_runtime] at t
        exact t
      · intro p X; rw [h,model_push,at_runtime]; exact p _

theorem spread_le {A B : VTy} : spread.{u} A ⊑ spread B ↔ A ⊑ B := by
  refine ⟨fun h x k => at_runtime.mp (h _ (at_runtime.mpr k)),?_⟩
  rintro h _ ⟨x,p,rfl⟩; exact at_runtime.mpr (h x p)

theorem inclusion (a b : T) :
    (∀ ρ : Env.{u}, eval ρ (base a) ⊑ eval ρ (base b)) ↔ ∀ σ, a.den σ ⊑ b.den σ := by
  simp only [eval_base,spread_le]
  constructor
  · intro p σ; have e : model.{u} (spread ∘ σ) = σ := by funext i; simp [model]
    simpa only [e] using p (spread ∘ σ)
  · exact fun p _ => p _

theorem holds_base (ρ : Env.{u}) (p : T) :
    holds ρ (base p) ↔ T.holds ordinary (model ρ) p := by
  rw [holds,eval_base,at_runtime]; rfl

end ProofSTT.Foundation.Universe.Program
