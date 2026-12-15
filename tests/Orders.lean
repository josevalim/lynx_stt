import ProofSTT.Foundation.Hierarchy

/-! Storage of one higher-order value and quantification over higher-order
variables have different rank requirements. Exercise both bounds. -/
namespace TestOrders
open ProofSTT.Foundation.Hierarchy Higher

example : FunctionRanks.Representable 0 1 1 := FunctionRanks.higher_output (by decide)
example : FunctionRanks.Representable 2 0 3 := (FunctionRanks.exact ..).mpr (by decide)
example : ¬ FunctionRanks.Representable 2 2 2 := FunctionRanks.same_level_impossible 2
example : ¬ FunctionRanks.Injects (FunctionRanks.Functions 1 0) (Domain 1) := by
  rw [FunctionRanks.cardinal]
  decide

def binary := Kind.fn .num (.fn .num .num)
def functional := Kind.fn binary .num

example : binary.level = 2 := rfl
example : binary.order = 1 := rfl
example : binary.cost = 0 := rfl
example : functional.order = 2 := rfl
example : functional.cost = 1 := rfl

def add : Form [] binary := .lam .num (.lam .num (.plus (.var (.next .here)) (.var .here)))
def six : Form [] .prop := .equal (.app (.app add (.num 2)) (.num 4)) (.num 6)
def applied : Form [] .prop :=
  .every functional (.equal (.app (.var .here) add.up) (.app (.var .here) add.up))

theorem zero : six.limited 0 := by
  simp [six,add,Form.limited,Kind.cost,Kind.order]

theorem one : applied.limited 1 := by
  simp [applied,add,Form.limited_up,Form.limited,functional,binary,Kind.cost,Kind.order]

example : ¬applied.limited 0 := fun h => (by decide : ¬functional.cost ≤ 0) h.1
example : Within 0 [] 0 six.claim := Form.claim_safe zero
example : Within 1 [] 0 applied.claim := Form.claim_safe one
example : ∀ ρ, ProofSTT.Ty.sub (Term.eval ρ 0 Term.truth) (Term.eval ρ 0 six.claim) :=
  (Order.lower_at zero).2.mpr rfl
example : ∀ ρ, ProofSTT.Ty.sub (Term.eval ρ 0 Term.truth) (Term.eval ρ 0 applied.claim) :=
  (Order.lower_at one).2.mpr (fun _ => rfl)

example : Order.Defines 1 (Rank.Numeric.witness 0) ∧ ¬Order.Defines 0 (Rank.Numeric.witness 0) :=
  Order.strict 0
example : ¬Order.Defines 2 (Rank.Numeric.witness 2) := (Order.strict 2).2

end TestOrders

def main : IO Unit := do
  for (n,p) in [(0,TestOrders.six),(1,TestOrders.applied)] do
    let a := p.claim
    unless a.valid [] 0 && a.bounded n do throw (IO.userError "compilation exceeded rank")
    if n > 0 && a.bounded (n-1) then throw (IO.userError "missing higher-rank quantifier")
  IO.println "Function-space and arithmetic rank checks passed."
