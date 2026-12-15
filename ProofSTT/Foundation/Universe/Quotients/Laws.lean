import ProofSTT.Foundation.Universe.Quotients.Classes

/-! The representation has no spurious points or identifications.
Class formation stays in the universe of the carrier. -/
namespace ProofSTT.Foundation.Universe.Quotients
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u

variable {ρ : Env.{u}} {x y a b p q t r s f g d z : Term}
  {A B U R S : Subset.{u}} {v w l z₀ : Obj.{u}} {i j k n : Nat}

theorem Link.sub : Link A R v ⊑ A := fun _ h => h.endpoints.2

theorem Link.same (h : Link A R v w) : Link A R v = Link A R w :=
  Ty.ext (fun _ k => h.symm.trans k) (fun _ k => h.trans k)

theorem eval_rep (e : eval ρ x = one v) (m : eval ρ a v) (r) :
    eval ρ (rep a r x) = boxes (Link (eval ρ a) (eval ρ r) v) := by
  rw [rep,eval_box,eval_block e m]

theorem eval_local (m : eval ρ a v) (r) :
    family ρ (rep a.up r.up (.var 0)) v = boxes (Link (eval ρ a) (eval ρ r) v) := by
  have k : eval (push (one v) ρ) a.up v := by rw [eval_up]; exact m
  rw [family,eval_rep (v := v) (x := .var 0) rfl k,eval_up,eval_up]

theorem eval_quotient (ρ : Env.{u}) (a r w) :
    eval ρ (quotient a r) w ↔
      ∃ v, eval ρ a v ∧ boxes (Link (eval ρ a) (eval ρ r) v) w := by
  change (∃ v, eval ρ a v ∧ family ρ (rep a.up r.up (.var 0)) v w) ↔ _
  exact exists_congr fun v => and_congr_right fun h => by rw [eval_local h]

theorem bound (ρ : Env.{u}) (a r) : eval ρ (quotient a r) ⊑ power (eval ρ a) := by
  intro w h
  obtain ⟨_,_,p⟩ := (eval_quotient ..).mp h
  exact ⟨_,Link.sub,p⟩

theorem formation (c : Closed U) (d : InU U (eval ρ a)) (r : Term) :
    InU U (eval ρ (quotient a r)) := c.down (c.pow d) (bound ρ a r)

theorem small (d : IsSmall (eval ρ a)) (r : Term) :
    IsSmall (eval ρ (quotient a r)) := d.pow.sub (bound ρ a r)

theorem intro (d : IsSmall (eval ρ a)) (h : holds ρ (typed x a)) (r : Term) :
    holds ρ (typed (rep a r x) (quotient a r)) := by
  obtain ⟨v,e,k⟩ := holds_typed.mp h
  have g : IsSmall (Link (eval ρ a) (eval ρ r) v) := d.sub Link.sub
  exact holds_typed.mpr ⟨_,(eval_rep e k _).trans (boxed g.witness),
    (eval_quotient ..).mpr ⟨v,k,g.witness⟩⟩

theorem exactness (d : IsSmall (eval ρ a)) (e : eval ρ x = one v) (k : eval ρ a v)
    (f : eval ρ y = one w) (l : eval ρ a w) (r : Term) :
    holds ρ (eqv (rep a r x) (rep a r y)) ↔ Link (eval ρ a) (eval ρ r) v w := by
  rw [holds_eqv,eval_rep e k,eval_rep f l]
  refine ⟨fun h => ?_,fun h => congrArg boxes h.same⟩
  have j : IsSmall (Link (eval ρ a) (eval ρ r) v) := d.sub Link.sub
  have q := box_ext j.witness ((congrFun h _).mp j.witness)
  rw [q]; exact .refl l

theorem sound (h : holds ρ (typed x a)) (k : holds ρ (typed y a))
    (p : eval ρ (.prod x y) ⊑ eval ρ r) :
    holds ρ (eqv (rep a r x) (rep a r y)) := by
  obtain ⟨v,e,m⟩ := holds_typed.mp h
  obtain ⟨w,f,n⟩ := holds_typed.mp k
  rw [eval_prod,e,f,product_one,one_le] at p
  rw [holds_eqv,eval_rep e m,eval_rep f n,(Link.edge m n p).same]

end ProofSTT.Foundation.Universe.Quotients
