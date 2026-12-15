import ProofSTT.Foundation

/-! Guards, polarity, extensional graph semantics, and transfer through
products, closed arrows and independent quantified data tests. -/
namespace ProofSTT.Foundation.Static.Tests
open Ty Algebra.Static

def ρ : Model := fun _ => empty
def σ : Assignment := fun _ => empty
def numeric := Form.guarded (.join .nil (.prod .nil (.var 0)))
def arrows := Form.guarded (.join .nil (.prod (.arr numeric numeric) (.var 0)))
def nested := Form.arr arrows (.meet (.neg .nil) (.arr numeric arrows))
def twoVars := Form.least (.join .nil
  (.prod .nil (.guarded (.join (.prod (.var 1) (.var 0)) (.atom "other")))))

example : regular numeric := rfl
example : regular nested := rfl
example : regular twoVars := rfl
example : regular (.least (.var 0)) := rfl
example : regular (.guarded (.var 0)) = false := rfl
example : regular (.guarded (.prod .nil (.neg (.var 0)))) = false := rfl
example : regular (.guarded (.prod .nil (.arr (.var 0) .bot))) = false := rfl
example : regular Descent.shape.guarded = false := rfl
example : translateRecursive numeric = some T.nat := rfl
example : translateRecursive Descent.shape.least = none := rfl
example : Descent.layer.positive := rfl
example : Descent.separate.certificate.check := Descent.separate.checked rfl (by decide)
example : ¬(convert Descent.shape.guarded).den ρ Regression.ident := Descent.excluded _
example : (convert Descent.shape.guarded).den ρ Execution.forever := by
  apply (Descent.accessible ρ _).mpr
  constructor
  rintro y ⟨_,x,h⟩
  exact False.elim (((Execution.diverges_iff _).mp (Execution.forever_diverges x)).2 ⟨y,h⟩)

example (h : Relation.Sub σ nested (.join .nil nested)) :
    (convert nested).den ρ ⊑ (convert (.join .nil nested)).den ρ :=
  Relation.transfer ρ σ rfl rfl h

example :
    ((convert (.all (.prod numeric (.var 0)))).den ρ ⊑ (convert twoVars).den ρ) ↔
    Relation.Sub σ (.all (.prod numeric (.var 0))) twoVars :=
  Relation.data_iff ρ σ rfl rfl

example (e : Relation.Edge) : Relation.graph [e,e] = Relation.graph [e] :=
  (Relation.graph_eq ..).mpr (by simp)

def closedTests : List Test := [⟨.nil,arrows,rfl,rfl⟩,⟨.nil,.bot,rfl,rfl⟩]

example : Relation.Preserves closedTests ρ σ := by
  apply (Relation.criterion ..).mpr
  apply Relation.missed_input _ (.atom "other") σ
  intro t m
  simp [closedTests] at m
  rcases m with rfl|rfl <;> exact fun e => Value.noConfusion e

example : preservesAll Relation.exceptional ρ σ ∧ ¬Relation.Preserves Relation.exceptional ρ σ :=
  Relation.different ρ σ

example : ¬Relation.Preserves [⟨.neg .bot,.bot,rfl,rfl⟩] ρ σ := by
  intro h
  obtain ⟨e,_,_,ok⟩ := Relation.necessary h 0
  obtain ⟨i,o⟩ := e
  have k := ok _ (.head _) σ (by cases i with
    | none => exact trivial
    | some => exact fun m => m)
  cases o <;> exact k

end ProofSTT.Foundation.Static.Tests
