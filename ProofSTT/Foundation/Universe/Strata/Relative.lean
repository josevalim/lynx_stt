import ProofSTT.Foundation.Universe.Strata.Indices

/-!
Speaking about a smaller model from the outside. Its variables
range over subsets of D. A name must itself lie in D. This condition
still matters when the surrounding model can name every subset of D.
-/
namespace ProofSTT.Foundation.Universe.Strata
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
universe u

variable {ρ : Env.{u}} {a b d p j : Term}

variable {U V D A : Subset.{u}} {x : Obj.{u}}

theorem size_iff (c : Hereditary U) (t : A ⊑ domain U) :
    InU U A ↔ ¬∃ R, Size.Separates (domain U) (Size.space A) R := by
  constructor
  · rintro p ⟨_,e⟩
    have m := Size.space_in c.toClosed p
    exact no_domain c.toClosed
      ((e.fits m.small).cover c.toClosed (c.pow m) (Ty.refl _))
  · intro h
    exact Classical.byContradiction fun n => h ⟨_,(bounded_of_missing c t n).separate⟩

noncomputable def within (D : Subset.{u}) (ρ : Env.{u}) : Term → Subset.{u}
  | .bot => Ty.empty
  | .lit v => one (runtime v)
  | .var n => D ⋒ ρ n
  | .join a b => within D ρ a ⋓ within D ρ b
  | .meet a b => within D ρ a ⋒ within D ρ b
  | .neg a => D ⋒ ∼ₜ (within D ρ a)
  | .prod a b => product (within D ρ a) (within D ρ b)
  | .arr a b => arrow (within D ρ a) (within D ρ b)
  | .iUnion a b => fun v => ∃ x, within D ρ a x ∧ within D (push (one x) ρ) b v
  | .all b => fun v => ∀ X, X ⊑ D → within D (push X ρ) b v
  | .box a => D ⋒ boxes (within D ρ a)

theorem bound (c : Closed U) (ρ : Env.{u}) (t : Term) :
    within (domain U) ρ t ⊑ domain U := by
  induction t generalizing ρ with
  | bot => exact fun _ h => h.elim
  | lit => rintro _ rfl; apply all_runtime c
  | var | neg | box => exact fun _ h => h.1
  | join _ _ l r => exact fun x h => h.elim (l _ x) (r _ x)
  | meet _ _ l _ => exact fun x h => l _ x h.1
  | prod _ _ l r =>
    rintro _ ⟨_,_,rfl,h,k⟩; exact paired c (l _ _ h) (r _ _ k)
  | arr => rintro _ ⟨_,_,rfl⟩; exact all_runtime c _
  | iUnion _ _ _ r => rintro x ⟨_,_,k⟩; exact r _ _ k
  | all _ ih => exact fun x h => ih _ x (h Ty.empty (fun _ k => k.elim))

def restrict (d : Term) : Term → Term
  | .bot => .bot
  | .lit v => .lit v
  | .var n => .meet d (.var n)
  | .join a b => .join (restrict d a) (restrict d b)
  | .meet a b => .meet (restrict d a) (restrict d b)
  | .neg a => .meet d (.neg (restrict d a))
  | .prod a b => .prod (restrict d a) (restrict d b)
  | .arr a b => .arr (restrict d a) (restrict d b)
  | .iUnion a b => .iUnion (restrict d a) (restrict d.up b)
  | .all b => .all (guard (inc (.var 0) d.up) (restrict d.up b))
  | .box a => .meet d (.box (restrict d a))

theorem eval_restrict (ρ : Env.{u}) (d t : Term) :
    eval ρ (restrict d t) = within (eval ρ d) ρ t := by
  induction t generalizing ρ d <;>
    simp only [restrict,eval_join,eval_meet,eval_neg,eval_prod,eval_arr,eval_box,eval_var,within, *]
  all_goals first | rfl | (funext x; simp only [eval_union,eval_all,eval_guard,holds_inc,
    eval_up,eval_var,push, *])

theorem restrict_valid {n} (s : valid n d) (k : valid n a) : valid n (restrict d a) := by
  induction a generalizing d n <;> simp only [restrict,valid,Bool.and_eq_true] at k ⊢
  case all _ ih =>
    have t := Term.valid_up s
    have e := ih t k
    simp [Term.guard,inc,select,top,notP,diff,squash,truth,valid,t,e]
  case iUnion _ _ l r => exact ⟨l s k.1,r (Term.valid_up s) k.2⟩
  all_goals first
    | exact k
    | exact ⟨s,k⟩
    | (rename_i l r; exact ⟨l s k.1,r s k.2⟩)
    | (rename_i h; exact ⟨s,h s k⟩)

theorem within_all (ρ : Env.{u}) (t : Term) :
    within any ρ t = eval ρ t := by
  have h (A : Subset.{u}) : A ⊑ any := fun _ _ => trivial
  have e (A : Subset.{u}) : any ⋒ A = A := Ty.ext (fun _ k => k.2) (fun _ k => ⟨trivial,k⟩)
  induction t generalizing ρ <;> simp only [within,eval,true_implies, *]

def model (d : Term) := restrict (domainTy d)
theorem eval_model : eval ρ (model d a) = within (domain (eval ρ d)) ρ a := by
  rw [model,eval_restrict,eval_domain]

theorem eval_outer : eval ρ (model names a) = eval ρ a := by
  rw [eval_model,eval_names,outer,within_all]

end ProofSTT.Foundation.Universe.Strata
