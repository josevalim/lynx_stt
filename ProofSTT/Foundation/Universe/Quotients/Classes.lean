import ProofSTT.Foundation.Universe.Check.Data

/-! Quotients of an arbitrary generating relation. A class consists
of the points belonging to every invariant subset containing its
representative. Type quantification supplies all the subsets. -/
namespace ProofSTT.Foundation.Universe.Quotients
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u

variable {ρ : Env.{u}} {x y a b p q t r s f g d z : Term}
  {A B U R S : Subset.{u}} {v w l z₀ : Obj.{u}} {i j k n : Nat}

def invariant (a r s : Term) :=
  eqv (.meet r (.prod (.meet a s) a)) (.meet r (.prod a (.meet a s)))

def block (a r x : Term) := Term.meet a (.all
  (guard (.meet (invariant a.up r.up (.var 0)) (inc x.up (.var 0))) (.var 0)))

def rep (a r x : Term) := Term.box (block a r x)
def quotient (a r : Term) := Term.iUnion a (rep a.up r.up (.var 0))
def descend (q t : Term) := Term.iUnion (readSet q) t

def respects (a r t : Term) := every a (every a.up
  (imp (inc (.prod (.var 1) (.var 0)) r.up.up) (eqv t.up t.under)))

/-- Finite zigzags stay inside A even when the generating relation
also contains pairs involving external points. -/
inductive Link (A R : Subset.{u}) : Obj.{u} → Obj.{u} → Prop
  | refl {v : Obj.{u}} : A v → Link A R v v
  | edge {v w : Obj.{u}} : A v → A w → R (node v w) → Link A R v w
  | symm {v w : Obj.{u}} : Link A R v w → Link A R w v
  | trans {v w l : Obj.{u}} : Link A R v w → Link A R w l → Link A R v l

theorem Link.endpoints (e : Link A R v w) : A v ∧ A w := by
  induction e with
  | refl h => exact ⟨h,h⟩
  | edge h k _ => exact ⟨h,k⟩
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact ⟨left.1,right.2⟩

def Stable (A R S : Subset.{u}) :=
  ∀ x y, A x → A y → R (node x y) → (S x ↔ S y)

theorem Link.map (e : Link A R v w) (h : Stable A R S) : S v ↔ S w := by
  induction e with
  | refl => exact Iff.rfl
  | edge p q r => exact h _ _ p q r
  | symm _ ih => exact ih.symm
  | trans _ _ l r => exact l.trans r

theorem minimal (m : A v) : Link A R v w ↔ ∀ S, Stable A R S → S v → S w := by
  refine ⟨fun e _ h => (e.map h).mp,?_⟩
  intro k
  apply k (Link A R v) _ (.refl m)
  intro x y p q r
  let e := Link.edge p q r
  exact ⟨fun l => l.trans e,fun l => l.trans e.symm⟩

theorem invariant_iff (ρ : Env.{u}) (a r s : Term) :
    holds ρ (invariant a r s) ↔ Stable (eval ρ a) (eval ρ r) (eval ρ s) := by
  rw [invariant,holds_eqv,eval_meet,eval_meet,eval_prod,eval_prod,eval_meet]
  constructor
  · intro e x y p q k
    have d := congrFun e (node x y)
    exact ⟨fun m => (at_node.mp ((d.mp ⟨k,at_node.mpr ⟨⟨p,m⟩,q⟩⟩).2)).2.2,
      fun m => (at_node.mp ((d.mpr ⟨k,at_node.mpr ⟨p,q,m⟩⟩).2)).1.2⟩
  · intro h
    apply Ty.ext
    · rintro _ ⟨k,x,y,rfl,⟨p,m⟩,q⟩
      exact ⟨k,at_node.mpr ⟨p,q,(h x y p q k).mp m⟩⟩
    · rintro _ ⟨k,x,y,rfl,p,q,m⟩
      exact ⟨k,at_node.mpr ⟨⟨p,(h x y p q k).mpr m⟩,q⟩⟩

theorem eval_block (e : eval ρ x = one v) (m : eval ρ a v) (r : Term) :
    eval ρ (block a r x) = Link (eval ρ a) (eval ρ r) v := by
  funext w
  apply propext
  simp only [block,eval_meet,Ty.meet,and_imp,eval_all,eval_guard,holds_both,invariant_iff,
    holds_inc,eval_up,e,eval_var,push,one_le]
  exact ⟨fun h => (minimal m).mpr h.2,fun h => ⟨h.endpoints.2,(minimal m).mp h⟩⟩

end ProofSTT.Foundation.Universe.Quotients
