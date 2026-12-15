import ProofSTT.Foundation.Universe.Calculus.Examples

/-! Collapse the two distinct codes of Prop to a single class.
A constant computation descends. Returning the input code cannot. -/
namespace ProofSTT.Foundation.Universe.Calculus
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u
open Check (levels declarations)
open Sorts (hasSort productAt lambdaAt applyAt imax motiveAt)
open Sequent

variable {Γ Δ : List E} {a b c d t x y f g p q r : E}
  {i j k n h : Nat} {s : Judgment}

namespace ExampleQuotient

def carrier := E.sort 0
def relation := E.sigma carrier carrier
def yes := E.equal (.point .nil) (.point .nil)
def no := E.void
def code := E.classOf carrier relation yes
def result := E.point (.atom "ok")
def target := E.singleton (.atom "ok")

def prop : Deriv 0 Γ (.form carrier 1) := .universe (Nat.le_refl 0)
def pairs : Deriv 0 Γ (.form relation 1) := .sigma prop prop
def positive : Deriv 0 Γ (.typed yes carrier) :=
  .name (.equality (.point .nil) (.point .nil)) (Nat.le_refl 0)
def negative : Deriv 0 Γ (.typed no carrier) := .name .void (Nat.le_refl 0)

def identified : Deriv 0 [] (.convert code (.classOf carrier relation no)) :=
  .identify positive negative (.pair prop prop positive negative)

def element : Deriv 0 [] (.typed code (.quot carrier relation)) :=
  .classOf prop pairs positive

def compatible : Deriv 0 [] (.respects carrier relation result) :=
  .respect rfl prop pairs (same (by unfold Scoped; decide) (a := result.term) rfl)

def descended : Deriv 0 [] (.typed (.descend code result) target) :=
  .descend (b := target) rfl prop pairs (.singleton _) element (.point _) compatible

def computed : Deriv 0 [] (.convert (.descend code result) result) :=
  .quotientBeta rfl prop pairs positive compatible

theorem unequal (ρ : Env.{u}) : eval ρ yes.term ≠ eval ρ no.term := by
  have v : eval ρ (identity truth truth) = eval ρ truth :=
    Ty.ext (fun _ ⟨_,_,p⟩ => p) (fun _ p => ⟨_,⟨rfl,rfl⟩,p⟩)
  change eval ρ (.box (identity truth truth)) ≠ eval ρ (.box .bot)
  rw [eval_box,v]
  exact fun e => Sorts.distinct ρ ((holds_eqv ..).mpr e.symm)

theorem no_identity (ρ : Env.{u}) :
    ¬holds ρ (Quotients.respects carrier.el relation.el (.var 0)) := by
  obtain ⟨x,l,d⟩ := holds_typed.mp ((positive (Γ := [])).closed ground ρ)
  obtain ⟨y,r,e⟩ := holds_typed.mp ((negative (Γ := [])).closed ground ρ)
  have z : Deriv 0 [] (.typed (.pair yes no) relation) := .pair prop prop positive negative
  have sub : eval ρ (.prod yes.term no.term) ⊑ eval ρ relation.el :=
    (holds_inc ..).mp (z.closed ground ρ).2
  rw [eval_prod,l,r,product_one,one_le] at sub
  intro c
  have k : one x = one y := (Quotients.respects_iff ..).mp c _ _ d e sub
  exact unequal ρ (l.trans (k.trans r.symm))

theorem reject (rs : List Rule) :
    (Certificate.mk [] truth (Quotients.respects carrier.el relation.el (.var 0)) rs).check = false :=
  Bool.eq_false_iff.mpr fun h => no_identity emptyEnv.{0} (Certificate.sound h _ ground _ rfl)

end ExampleQuotient

end ProofSTT.Foundation.Universe.Calculus
