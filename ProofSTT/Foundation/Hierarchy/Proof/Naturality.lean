import ProofSTT.Foundation.Hierarchy.Proof.Dependent

/-! Substitution commutes with the derived graph operations. This is
syntactic equality so replay does not have to know a conversion oracle. -/
namespace ProofSTT.Foundation.Hierarchy
open Term

namespace Term

theorem bind_congr {Γ : Scope} {a : Term} {i} (h : a.valid Γ i)
    {r s : Nat → Term} (v : ∀ n j, Γ[n]? = some j → r n = s n) : a.bind r = a.bind s := by
  have ext {Γ : Scope} {r s : Nat → Term} (v : ∀ n j, Γ[n]? = some j → r n = s n) (k) :
      ∀ n j, (k::Γ)[n]? = some j → liftSub r n = liftSub s n := by
    rintro (_|n) j e
    · rfl
    · exact congrArg Term.up (v n j e)
  induction a generalizing Γ i r s <;> simp only [valid,Bool.and_eq_true,bind] at h ⊢
  case var => exact v _ _ (beq_iff_eq.mp h)
  case iUnion _ _ _ l m => rw [l h.1 v,m h.2 (ext v _)]
  case all _ _ m => rw [m h (ext v _)]
  case arr _ _ l m => rw [l h.1.2 v,m h.2 v]
  case box _ m => cases i <;> first | contradiction | rw [m h v]
  all_goals first | rfl | (rename_i l m; rw [l h.1 v,m h.2 v]) | (rename_i m; rw [m h v])

theorem bind_closed {a : Term} {i} (h : a.valid [] i) (s : Nat → Term) : a.bind s = a :=
  (bind_congr (s := Term.var) h (by simp)).trans (bind_id a)

theorem up_closed {a : Term} {i} (h : a.valid [] i) : a.up = a := by
  have e := bind_closed h (Term.var ∘ Nat.succ)
  rwa [← bind_rename,bind_id] at e

variable (s : Nat → Term) (i : Nat) (a b : Term)

theorem bind_under : a.under.bind (liftSub (liftSub s)) = (a.bind (liftSub s)).under := by
  simp only [under,bind_rename,rename_bind]
  apply congrArg (fun r => a.bind r)
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    change (s n).up.up = (s n).up.under
    simp only [up,under,rename_comp]; rfl

theorem bind_inc : (inc i a b).bind s = inc i (a.bind s) (b.bind s) := rfl
theorem bind_eqv : (eqv i a b).bind s = eqv i (a.bind s) (b.bind s) := rfl

theorem bind_select : (select a b).bind s = select (a.bind s) (b.bind s) := by
  change iUnion 0 (.meet truth (a.bind s)) (b.up.bind (liftSub s)) = _
  rw [bind_up]; rfl

theorem bind_collect : (collect i a).bind s = collect i (a.bind (liftSub s)) := by
  simp only [collect,refineBy,bind,bind_select]; rfl

theorem bind_decode : (decodeSet i a).bind s = decodeSet i (a.bind s) := by
  simp only [decodeSet,ex,bind,bind_select,memberOf,bind_inc,bind_up]; rfl

theorem bind_fiber : (fiber i a b).bind s = fiber i (a.bind s) (b.bind s) := by
  simp only [fiber,bind_collect,bind_inc,bind,bind_up]; rfl

theorem bind_apply : (applyTo i a b).bind s = applyTo i (a.bind s) (b.bind s) := by
  rw [applyTo,bind_fiber,bind_decode]; rfl

end Term

variable {i j k : Nat} (u : Promotion i k) (v : Promotion j k) (s : Nat → Term) (a b : Term)

theorem Promotion.bind_send : (u.send a).bind s = u.send (a.bind s) := by
  induction u with
  | id => rfl
  | step p h => simp only [send,liftSet,Term.bind,h]; rfl

theorem Promotion.bind_back : (u.back a).bind s = u.back (a.bind s) := by
  induction u generalizing a with
  | id => rfl
  | step p h => rw [back,back,h,bind_decode]

theorem Mixed.bind_app : (app u v a b).bind s = app u v (a.bind s) (b.bind s) := by
  rw [app,app,v.bind_back,bind_apply,u.bind_send]

theorem Mixed.bind_lam : (lam u v a b).bind s = lam u v (a.bind s) (b.bind (liftSub s)) := by
  simp only [lam,sum,Term.bind,u.bind_send,v.bind_send]; rfl

theorem Mixed.inst_app (x : Term) :
    (app u v a b).inst x = app u v (a.inst x) (b.inst x) := bind_app ..

namespace Derivation
variable {Γ : Scope} {Δ : Context} {x y : Term}

def convert {a b : Term} (d : Derivation Γ Δ i a b) (l : a = x) (r : b = y) :
    Derivation Γ Δ i x y :=
  ⟨d.code,by rw [← l,← r]; exact d.checked⟩

end Derivation
end ProofSTT.Foundation.Hierarchy
