import ProofSTT.Foundation.Universe.Indexed.Computation

/-!
A declaration is finite input to a proof instruction. The checker
reconstructs the fixed point, index checks and branch obligations.
Even the empty family requires a well-formed signature.
-/
namespace ProofSTT.Foundation.Universe.Check
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u
open Indexed (Decl Constructor Branch)

inductive FamilyRule where
  | form
  | fiber (i : Term)
  | intro (k : Constructor) (x f : Term)
  | forget (t i : Term)
  | index (t : Term)
  | indexEq (t i : Term)
  | unfold
  | increasing
  | induct (p : Term)
  | compute (p : Term) (bs : List Branch) (t : Term)
  | function (p : Term) (bs : List Branch)
  | beta (p : Term) (bs : List Branch) (k : Constructor) (x f : Term)
  deriving Repr

namespace FamilyRule

def title (d : Decl) (domain : Term) : FamilyRule → Term
  | .form => named domain d.all
  | .fiber i => named domain (d.atIndex i)
  | .intro k x f => typed (k.nodeAt x f) (d.atIndex (k.result.inst x))
  | .forget t _ => typed t d.all
  | .index t => typed (Indexed.indexOf t) d.indices
  | .indexEq t i => eqv (Indexed.indexOf t) i
  | .unfold => eqv d.all (sumTy d.labels (Indexed.args d.ports d.filter d.all))
  | .increasing => Term.increasing (Indexed.layerTy d.labels d.ports d.filter)
  | .induct p => every d.all p
  | .compute p bs t => typed (d.run bs t) (p.inst t)
  | .function p bs => typed (d.recursor bs) (piTy d.all p)
  | .beta _ bs k x f => eqv (d.run bs (k.nodeAt x f)) (d.computeRHS bs k x f)

/-- Check scope directly even for syntax erased in the conclusion,
including unused branches and motives over the empty family. -/
def valid (d : Decl) (n : Nat) : FamilyRule → Bool
  | .intro k .. => decide (k ∈ d.constructors)
  | .induct p => p.valid (n+1)
  | .compute p bs _ | .function p bs => p.valid (n+1) && d.complete n bs
  | .beta p bs k .. => p.valid (n+1) && d.complete n bs && decide (k ∈ d.constructors)
  | _ => true

def each (n : Nat) (Γ : Context) (d : Decl) (p : Constructor → Term) :=
  d.constructors.map (fun k => fact n Γ (p k))

def goals (d : Decl) (n : Nat) (Γ : Context) : FamilyRule → List Goal
  | .form | .unfold | .increasing => []
  | .fiber i => [fact n Γ (typed i d.indices)]
  | .intro k x f => [fact n Γ (typed x k.fields),fact n Γ (typed f ((k.kids d.all).inst x))]
  | .forget t i => [fact n Γ (typed t (d.atIndex i))]
  | .index t => [fact n Γ (typed t d.all)]
  | .indexEq t i => [fact n Γ (typed t (d.atIndex i)),fact n Γ (single i)]
  | .induct p => each n Γ d (d.caseGoal p)
  | .compute p bs t => fact n Γ (typed t d.all) :: each n Γ d (d.stepGoal p bs)
  | .function p bs => each n Γ d (d.stepGoal p bs)
  | .beta p bs k x f => fact n Γ (typed x k.fields) ::
      fact n Γ (typed f ((k.kids d.all).inst x)) :: each n Γ d (d.stepGoal p bs)

def step (d : Decl) (domain : Term) (r : FamilyRule) (g : Goal) :=
  if d.valid g.depth && r.valid d g.depth then
    claim g (r.title d domain) (fact g.depth g.ctx (d.spec domain) :: r.goals d g.depth g.ctx)
  else none

theorem branches {ρ : Env.{u}} {n Γ d p} (e : Satisfies ρ Γ)
    (h : Solved.{u} (some (each n Γ d p))) :
    ∀ k ∈ d.constructors, holds ρ (p k) :=
  fun k m => Valid.fact (h _ (List.mem_map.mpr ⟨k,m,rfl⟩)) e

theorem sound (d : Decl) (domain : Term) (r : FamilyRule) (g : Goal)
    (h : Solved.{u} (r.step d domain g)) : Valid.{u} g := by
  unfold step at h
  split at h <;> try contradiction
  rename_i v
  obtain ⟨ok,w⟩ := Bool.and_eq_true_iff.mp v
  apply claim_sound h
  intro ρ e ps
  obtain ⟨sp,k⟩ := solved_cons.mp ps
  have a := (Indexed.spec_iff ..).mp (sp.fact e)
  cases r <;> simp only [title,goals,valid] at w k ⊢
  case form => exact (holds_named ..).mpr (a.all ok)
  case fiber => exact (holds_named ..).mpr (a.atIndex ok _)
  case intro =>
    obtain ⟨p,q⟩ := (solved_two ..).mp k
    exact Indexed.intro a ok (of_decide_eq_true w) (p.fact e) (q.fact e)
  case forget =>
    obtain ⟨z,l,m⟩ := holds_typed.mp (((solved_one ..).mp k).fact e)
    exact holds_typed.mpr ⟨z,l,m.1⟩
  case index => exact Indexed.readIndex a ok (((solved_one ..).mp k).fact e)
  case indexEq =>
    obtain ⟨p,q⟩ := (solved_two ..).mp k
    exact Indexed.atIndex_eq ok (p.fact e) (q.fact e)
  case unfold => exact (holds_eqv ..).mpr (Indexed.unfold_at ..)
  case increasing => exact (increasing_iff ..).mpr (Indexed.monotone ρ _ _ _)
  case induct => exact Indexed.inductionOn a ok (branches e k)
  case compute =>
    obtain ⟨p,q⟩ := solved_cons.mp k
    exact Indexed.computeAt a ok (branches e q) (p.fact e)
  case function => exact Indexed.asFunction a ok (branches e k)
  case beta =>
    obtain ⟨p,q⟩ := solved_cons.mp k
    obtain ⟨l,m⟩ := solved_cons.mp q
    exact Indexed.betaAt a ok (of_decide_eq_true (Bool.and_eq_true_iff.mp w).2)
      (branches e m) (p.fact e) (l.fact e)

end FamilyRule
end ProofSTT.Foundation.Universe.Check
