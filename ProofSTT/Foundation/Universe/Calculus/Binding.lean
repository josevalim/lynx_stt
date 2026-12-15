import ProofSTT.Foundation.Universe.Calculus.Macros

/-! Elaboration commutes with renaming and simultaneous substitution,
including when either operation crosses a proof-erasing binder. -/
namespace ProofSTT.Foundation.Universe.Calculus
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u
open Check (levels declarations)
open Sorts (hasSort productAt lambdaAt applyAt imax motiveAt)

namespace E

theorem term_rename (x : E) (r) : (x.rename r).term = x.term.rename r := by
  induction x generalizing r <;>
    simp only [rename,term, *, from_rename,lift_vars,bind_read,bind_product,bind_apply,bind_lambda,bind_sum,bind_identity,bind_trunc,
      bind_sort,bind_rep,bind_descend,bind_quotient,bind_projL,bind_projR,bind_truth,Omega.Term.bind] <;> rfl

theorem lift_terms (s) :
    E.term ∘ E.liftSub s = Omega.Term.liftSub (E.term ∘ s) := by
  funext n
  cases n with
  | zero => rfl
  | succ n => exact term_rename ..

theorem term_bind (x : E) (s) : (x.bind s).term = x.term.bind (E.term ∘ s) := by
  induction x generalizing s <;>
    simp only [bind,term, *, lift_terms,bind_read,bind_product,bind_apply,bind_lambda,bind_sum,bind_identity,bind_trunc,
      bind_sort,bind_rep,bind_descend,bind_quotient,bind_projL,bind_projR,bind_truth,Omega.Term.bind] <;> rfl

theorem term_shift (x : E) : x.shift.term = x.term.up := term_rename ..

theorem el_shift (x : E) : x.shift.el = x.el.up := by
  simp only [el,term_shift,up,from_rename,bind_read]

theorem term_inst (x y : E) : (x.inst y).term = x.term.inst y.term := by
  have e : E.term ∘ Foundation.push y E.var = Foundation.push y.term Term.var := by
    funext i; cases i <;> rfl
  rw [inst,term_bind,e]; rfl

theorem el_inst (x y : E) : (x.inst y).el = x.el.inst y.term := by
  rw [el,term_inst,el,Omega.Term.inst,Omega.Term.inst,bind_read]

theorem el_motive (x y p : E) : (x.motive y p).el = motiveAt x.el y.term p.term := by
  rw [motive,el_inst,el_inst,term_shift]; rfl

theorem typed_scope {x : E} {n} (s : x.scopedAt n) : x.term.valid n := by
  induction x generalizing n <;> simp only [scopedAt,Bool.and_eq_true] at s
  case pi i a b u v =>
    cases i <;> simp [term,productAt,valid,u s.1,v s.2]
  case lam i a b u v =>
    cases i <;> simp [term,lambdaAt,truth,valid,u s.1,v s.2]
  case apply i a b u v =>
    cases i <;> simp [term,applyAt,truth,valid,u s.1,v s.2]
  case classOf u v w => simp [term,u s.1,v s.2.1,w s.2.2]
  all_goals first | exact s | rfl |
    (rename_i l r; simp [term,identity,valid,l s.1,r s.2]) |
    (rename_i l; simp [term,projL,projR,collect,refineBy,top,valid,l s]) |
    simp [term,valid]

end E
end ProofSTT.Foundation.Universe.Calculus
