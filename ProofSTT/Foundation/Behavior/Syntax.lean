import ProofSTT.Foundation.Behavior.Tests
import ProofSTT.Foundation.Postfixed

/-!
Two presentations entirely within the algebra. The first is a
singleton arrow inclusion. The second is a positive greatest fixed
point of a relation on pairs. Both are finite syntax.
-/
namespace ProofSTT.Foundation.T

def approximates (x y : T) := inc (.arr y .bot) (.arr x .bot)
def contextual (x y : T) := eqv (.arr y .bot) (.arr x .bot)

end ProofSTT.Foundation.T

namespace ProofSTT.Foundation.Behavior
open Ty Execution

variable {x y z f g a b u v : Val} {σ τ : Env} {c d e : Cmd} {r s : Result}
open T
variable {ρ : Model} {i j l m t : T}

def action (rel f x g y : T) :=
  orP (failsAt g y) (orP (divergesAt f x)
    (squash (.meet (.prod (image f x) (image g y)) rel)))

def components (rel x y : T) :=
  orP (inc y .nil) (andP (action rel (.lit head) x (.lit head) y)
    (action rel (.lit tail) x (.lit tail) y))

def formula (rel x y : T) :=
  andP (iffP (inc x .nil) (inc y .nil))
    (andP (components rel x y) (every top (action rel.up x.up (.var 0) y.up (.var 0))))

def pairs (p : T) :=
  T.iUnion top (.iUnion top (whenTrue p (.prod (.var 1) (.var 0))))

def body := pairs (formula (.var 2) (.var 1) (.var 0))
def simulation := body.nu
theorem positive : body.positive := by decide +kernel
theorem closed : simulation.scopedAt 0 := scoped_nu (by decide +kernel : body.scopedAt 1)

theorem below_iff (p : i.den ρ = one x) (q : j.den ρ = one y) :
    holds ordinary ρ (approximates i j) ↔ Below x y := by
  rw [approximates,holds_inc]
  change ordinary (j.den ρ) empty ⊑ ordinary (i.den ρ) empty ↔ _
  rw [p,q,singleton]

theorem contextual_iff (p : i.den ρ = one x) (q : j.den ρ = one y) :
    holds ordinary ρ (contextual i j) ↔ Same x y :=
  and_congr (below_iff p q) (below_iff q p)

def unpack (A : VTy) : Relation := fun a b => A (.cons a b)

theorem action_iff (rel : T) (p : i.den ρ = one f) (q : j.den ρ = one x)
    (k : l.den ρ = one g) (m' : m.den ρ = one y) :
    holds ordinary ρ (action rel i j l m) ↔
      Lift (unpack (rel.den ρ)) (.call f x) (.call g y) := by
  rw [action,holds_or,holds_or,fails_iff ρ k m',T.diverges_iff ρ p q,holds_squash,lift_iff]
  apply or_congr_right
  apply or_congr_right
  change (∃ v, pair ((image i j).den ρ) ((image l m).den ρ) v ∧ rel.den ρ v) ↔ _
  constructor
  · rintro ⟨v,u,d⟩
    cases v <;> try contradiction
    exact ⟨_,_,(image_iff ρ _ p q).mp u.1,(image_iff ρ _ k m').mp u.2,d⟩
  · rintro ⟨v,w,u,d,h⟩
    exact ⟨.cons v w,⟨(image_iff ρ _ p q).mpr u,(image_iff ρ _ k m').mpr d⟩,h⟩

theorem nil_iff (p : i.den ρ = one x) :
    holds ordinary ρ (inc i .nil) ↔ x = .nil := by
  rw [holds_inc,show eval ordinary ρ i = one x from p,one_sub]; rfl

theorem components_iff (rel : T) (p : i.den ρ = one x) (q : j.den ρ = one y)
    (h : Cmd.isNil x = Cmd.isNil y) :
    holds ordinary ρ (components rel i j) ↔ Cell (unpack (rel.den ρ)) x y := by
  rw [components,holds_or,nil_iff q,holds_and,
    action_iff rel (f := head) rfl p (g := head) rfl q,
    action_iff rel (f := tail) rfl p (g := tail) rfl q,cell_iff h]

theorem formula_iff (rel : T) (p : i.den ρ = one x) (q : j.den ρ = one y) :
    holds ordinary ρ (formula rel i j) ↔ Step (unpack (rel.den ρ)) x y := by
  have act (a) : holds ordinary (push (one a) ρ) (action rel.up i.up (.var 0) j.up (.var 0)) ↔
      Lift (unpack (rel.den ρ)) (.call x a) (.call y a) := by
    rw [action_iff rel.up ((eval_up ..).trans p) rfl ((eval_up ..).trans q) rfl]
    rw [den,eval_up]
  rw [formula,holds_and,holds_iff,nil_iff p,nil_iff q,← nil_shape,holds_and,holds_every]
  simp only [act,eval_top,any,true_implies]
  exact ⟨fun ⟨k,t,h⟩ => ⟨k,(components_iff rel p q k).mp t,h⟩,
    fun k => ⟨k.shape,(components_iff rel p q k.shape).mpr k.cell,k.app⟩⟩

end ProofSTT.Foundation.Behavior
