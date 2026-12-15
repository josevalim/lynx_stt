import ProofSTT.Foundation.Universe.Calculus.Auto.Equations

/-! Bounded proof synthesis. The parameter limits recursive search
depth. Failure carries no evidence of inequivalence or ill typing. -/
namespace ProofSTT.Foundation.Universe.Calculus.Auto
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u
open Check (levels declarations)
open Sorts (hasSort productAt lambdaAt applyAt imax motiveAt)
open Sequent
open E (scopedAt)

variable {Γ Δ : List E} {a b c d t x y f g p q r : E}
  {i j k n h : Nat} {s : Judgment}

private def build (h : Nat) (rules : List Rewrite) : Nat → Search h
  | 0 => ⟨fun _ _ _ => none,fun _ _ _ => none,fun _ _ _ => none,fun _ _ => none⟩
  | k+1 =>
    let s := build h rules k
    ⟨form s,check s,convert s,reduceWith rules s⟩

def search (h fuel : Nat) (rules : List Rewrite := []) := build h rules fuel

def certificate (h fuel : Nat) (s : Judgment) (rules : List Rewrite := []) : Option Certificate :=
  let eng := search h fuel rules
  match s with
  | .typed t a => (eng.check [] t a).map Deriv.certificate
  | .form a i => (eng.form [] a i).map Deriv.certificate
  | .convert x y => (eng.convert [] x y).map Deriv.certificate
  | .respects a r t => (eng.assent [] a r t).map Deriv.certificate
  | .constant a t => (eng.constant [] a t).map Deriv.certificate

variable {rules : List Rewrite}

theorem derived {c : Certificate} {fuel} (k : certificate h fuel s rules = some c) :
    ∃ d : Deriv h [] s, c = d.certificate := by
  cases s <;> simp only [certificate,Option.map_eq_some_iff] at k
  all_goals first | contradiction | (obtain ⟨d,_,rfl⟩ := k; exact ⟨d,rfl⟩)

theorem accepted {c : Certificate} {fuel} (k : certificate h fuel s rules = some c) : c.check := by
  obtain ⟨d,rfl⟩ := derived k; exact d.accepted

theorem sound {c : Certificate} {fuel} (k : certificate h fuel s rules = some c)
    (d : Supports.{u} h) (ρ : Env.{u}) : holds ρ s.claim := by
  obtain ⟨e,_⟩ := derived k
  exact e.closed d ρ

theorem source_scope {c : Certificate} {fuel} (k : certificate h fuel s rules = some c) :
    s.validAt 0 := by
  obtain ⟨e,_⟩ := derived k
  exact e.scoped trivial

/-- Synthesis has to solve both judgments. The extra certificate
includes the resulting universe level. -/
def certify (h fuel : Nat) (x a : E) (rules : List Rewrite := []) : Option (Certificate × Nat × Certificate) := do
  let d ← (search h fuel rules).check [] x a
  return (d.certificate,d.regular.1,d.typeCert)

theorem checked {c b : Certificate} {fuel} (k : certify h fuel x a rules = some (c,i,b)) :
    c.check ∧ b.check ∧ c.rhs = (Judgment.typed x a).claim ∧
      b.rhs = (Judgment.form a i).claim := by
  unfold certify at k
  cases j : (search h fuel rules).check [] x a with
  | none => simp [j] at k
  | some d =>
    simp [j] at k
    obtain ⟨rfl,rfl,rfl⟩ := k
    exact ⟨d.accepted,d.type_checked,rfl,rfl⟩

end ProofSTT.Foundation.Universe.Calculus.Auto
